#include "chc/chc_linear_ts.hpp"

#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"
#include "model/mbp/lra_qe.hpp"

#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <functional>
#include <memory>
#include <optional>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace helix::chc::tpa_detail {

// =========================================================================
// Shared Utilities & Formula Normalizers
// =========================================================================

bool is_timed_out(const TimeoutHandler* timeout) {
    return timeout && timeout->is_termination_requested();
}


int64_t compute_slice_ms(const TimeoutHandler* timeout, int64_t cap_ms,
                         int64_t min_ms, int div_rem) {
    if (!timeout || !timeout->has_timeout()) return cap_ms;
    int64_t rem = timeout->remaining_ms();
    if (rem <= 0) return 1;
    int64_t share = std::max<int64_t>(min_ms, rem / std::max(1, div_rem));
    return std::min<int64_t>(rem, std::min<int64_t>(cap_ms, share));
}


namespace {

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


} // namespace

bool is_pure_over_vars(const Term* t, const std::unordered_set<TermVariable*>& allowed) {
    if (!t || term_has_leaked_aux_symbol(t)) return false;
    for (TermVariable* fv : t->free_vars()) {
        if (!allowed.count(fv)) return false;
    }
    return true;
}

bool extract_const_rational(const Term* t, Rational& out) {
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
        if (extract_const_rational(t->as_app()->param(0), sub)) {
            out = -sub;
            return true;
        }
    }
    if (t->is_application() && t->as_app()->function()->name() == smtlib::TO_REAL &&
        t->as_app()->num_params() == 1) {
        return extract_const_rational(t->as_app()->param(0), out);
    }
    if (t->is_application() && t->as_app()->function()->name() == smtlib::DIVIDE &&
        t->as_app()->num_params() == 2) {
        Rational a, b;
        if (extract_const_rational(t->as_app()->param(0), a) &&
            extract_const_rational(t->as_app()->param(1), b) && !b.is_zero()) {
            out = a / b;
            return true;
        }
    }
    return false;
}


namespace {

bool extract_pos_int_const(const Term* t, BigInt& out) {
    Rational r;
    if (!extract_const_rational(t, r) || !r.is_integral()) return false;
    BigInt n = r.numerator();
    if (n <= BigInt(0)) return false;
    out = std::move(n);
    return true;
}

// Compute the unshared tree node count of `root` (saturated at `cap + 1`) in O(dag_size) time.

} // namespace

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

// Fold `(to_real c)` -> `c.0`, push `to_real` through `ite` and unary `-`,
// eliminating spurious mixed LIRA overhead in LRA benchmarks.

namespace {

Term* normalize_arith_terms(Theory& th, Term* root, const TimeoutHandler* timeout = nullptr) {
    if (!root) return nullptr;
    Term* res = transform_term(
        th, root,
        [&](Term* t) -> Term* {
            if (!t || !t->is_application()) return t;
            auto* app = t->as_app();
            if (app->function()->name() == smtlib::TO_REAL && app->num_params() == 1) {
                Term* arg = app->param(0);
                Rational r;
                if (extract_const_rational(arg, r)) {
                    return th.constant(r, th.real_sort());
                }
                if (arg->is_application() && arg->as_app()->function()->name() == smtlib::ITE &&
                    arg->as_app()->num_params() == 3) {
                    Term* cond = arg->as_app()->param(0);
                    Term* tr = arg->as_app()->param(1);
                    Term* er = arg->as_app()->param(2);
                    Rational rt, re;
                    Term* tr_real = extract_const_rational(tr, rt)
                                        ? static_cast<Term*>(th.constant(rt, th.real_sort()))
                                        : static_cast<Term*>(th.term(app->function(), tr));
                    Term* er_real = extract_const_rational(er, re)
                                        ? static_cast<Term*>(th.constant(re, th.real_sort()))
                                        : static_cast<Term*>(th.term(app->function(), er));
                    return th.mk_ite(cond, tr_real, er_real);
                }
            }
            return t;
        },
        [&]() { return is_timed_out(timeout); });
    return res ? res : root;
}


} // namespace

Term* rename_state_vars(Theory& th, Term* formula,
                        const std::vector<TermVariable*>& from_vars,
                        const std::vector<TermVariable*>& to_vars,
                        const std::vector<TermVariable*>& local_vars,
                        std::string_view local_prefix) {
    if (!formula) return th.true_term();
    std::unordered_map<TermVariable*, Term*> subst;
    subst.reserve(from_vars.size() + local_vars.size() + 1);
    const size_t n = std::min(from_vars.size(), to_vars.size());
    for (size_t i = 0; i < n; ++i) {
        if (from_vars[i] != to_vars[i]) subst[from_vars[i]] = to_vars[i];
    }
    for (TermVariable* lv : local_vars) {
        if (!subst.count(lv)) {
            subst[lv] = th.create_fresh_term_variable(local_prefix, lv->sort());
        }
    }
    if (subst.empty()) return formula;
    return substitute_term(th, formula, subst);
}


Term* rename_state_and_primed(Theory& th, Term* formula,
                              const std::vector<TermVariable*>& x_from,
                              const std::vector<TermVariable*>& x_to,
                              const std::vector<TermVariable*>& xp_from,
                              const std::vector<TermVariable*>& xp_to,
                              const std::vector<TermVariable*>& local_vars,
                              std::string_view local_prefix) {
    if (!formula) return th.true_term();
    std::unordered_map<TermVariable*, Term*> subst;
    subst.reserve(x_from.size() + xp_from.size() + local_vars.size() + 1);
    const size_t n = std::min(x_from.size(), x_to.size());
    for (size_t i = 0; i < n; ++i) {
        if (x_from[i] != x_to[i]) subst[x_from[i]] = x_to[i];
    }
    const size_t m = std::min(xp_from.size(), xp_to.size());
    for (size_t i = 0; i < m; ++i) {
        if (xp_from[i] != xp_to[i]) subst[xp_from[i]] = xp_to[i];
    }
    for (TermVariable* lv : local_vars) {
        if (!subst.count(lv)) {
            subst[lv] = th.create_fresh_term_variable(local_prefix, lv->sort());
        }
    }
    if (subst.empty()) return formula;
    return substitute_term(th, formula, subst);
}

// Try to solve a single equality atom `eq_atom` for a target variable `v` in `target_ok(v)`:

namespace {

// Handles `v = rhs`, `rhs = v`, Bool `(not (= v rhs))` -> `v = !rhs`,
// arithmetic offset `(+ v c) = rhs` -> `v = (- rhs c)`, and BV offset `(bvadd v c) = rhs` -> `v = (bvsub rhs c)`.
bool try_solve_atom_for_var(Theory& th,
                            Term* c,
                            const std::function<bool(TermVariable*)>& target_ok,
                            TermVariable*& out_var,
                            Term*& out_rhs,
                            size_t max_rhs_dag = 160) {
    out_var = nullptr;
    out_rhs = nullptr;
    if (!c) return false;

    // Direct Bool literal `v` or `(not v)`
    if (c->is_variable() && c->sort()->real_sort()->is_bool_sort() && target_ok(c->as_var())) {
        out_var = c->as_var();
        out_rhs = th.true_term();
        return true;
    }
    if (c->is_application() && c->as_app()->function()->name() == smtlib::NOT &&
        c->as_app()->num_params() == 1) {
        Term* inner = c->as_app()->param(0);
        if (inner->is_variable() && inner->sort()->real_sort()->is_bool_sort() &&
            target_ok(inner->as_var())) {
            out_var = inner->as_var();
            out_rhs = th.false_term();
            return true;
        }
        // `(not (= v rhs))` for Bool `v` => `v = (not rhs)`
        if (inner->is_application() && inner->as_app()->function()->name() == smtlib::EQUALS &&
            inner->as_app()->num_params() == 2) {
            Term* a = inner->as_app()->param(0);
            Term* b = inner->as_app()->param(1);
            if (a->sort()->real_sort()->is_bool_sort()) {
                if (a->is_variable() && target_ok(a->as_var()) &&
                    !term_contains_var(b, a->as_var()) && dag_size(b) <= max_rhs_dag) {
                    out_var = a->as_var();
                    out_rhs = th.mk_not(b);
                    return true;
                }
                if (b->is_variable() && target_ok(b->as_var()) &&
                    !term_contains_var(a, b->as_var()) && dag_size(a) <= max_rhs_dag) {
                    out_var = b->as_var();
                    out_rhs = th.mk_not(a);
                    return true;
                }
            }
        }
        return false;
    }

    if (!c->is_application() || c->as_app()->function()->name() != smtlib::EQUALS ||
        c->as_app()->num_params() != 2) {
        return false;
    }
    Term* lhs = c->as_app()->param(0);
    Term* rhs = c->as_app()->param(1);

    // 1. Direct `v = e` or `e = v`
    if (lhs->is_variable() && target_ok(lhs->as_var()) &&
        !term_contains_var(rhs, lhs->as_var()) && dag_size(rhs) <= max_rhs_dag) {
        out_var = lhs->as_var();
        out_rhs = rhs;
        return true;
    }
    if (rhs->is_variable() && target_ok(rhs->as_var()) &&
        !term_contains_var(lhs, rhs->as_var()) && dag_size(lhs) <= max_rhs_dag) {
        out_var = rhs->as_var();
        out_rhs = lhs;
        return true;
    }

    // 2. Invertible 2-arg offset `(+ v c) = other` / `(bvadd v c) = other` / `(- v c) = other`
    auto try_invert_side = [&](Term* expr_side, Term* other_side) -> bool {
        if (!expr_side->is_application() || expr_side->as_app()->num_params() != 2) return false;
        auto* app = expr_side->as_app();
        std::string_view fn = app->function()->name();
        Term* p0 = app->param(0);
        Term* p1 = app->param(1);
        Sort* rs = expr_side->sort()->real_sort();

        if (fn == smtlib::PLUS && (rs->is_int_sort() || rs->is_real_sort())) {
            Sort* s2[2] = {rs, rs};
            FunctionSymbol* minus_f = th.get_function(smtlib::MINUS, s2);
            if (p0->is_variable() && target_ok(p0->as_var()) &&
                !term_contains_var(p1, p0->as_var()) &&
                !term_contains_var(other_side, p0->as_var()) &&
                dag_size(other_side) + dag_size(p1) <= max_rhs_dag) {
                out_var = p0->as_var();
                out_rhs = th.term(minus_f, other_side, p1);
                return true;
            }
            if (p1->is_variable() && target_ok(p1->as_var()) &&
                !term_contains_var(p0, p1->as_var()) &&
                !term_contains_var(other_side, p1->as_var()) &&
                dag_size(other_side) + dag_size(p0) <= max_rhs_dag) {
                out_var = p1->as_var();
                out_rhs = th.term(minus_f, other_side, p0);
                return true;
            }
        } else if (fn == smtlib::MINUS && (rs->is_int_sort() || rs->is_real_sort())) {
            Sort* s2[2] = {rs, rs};
            if (p0->is_variable() && target_ok(p0->as_var()) &&
                !term_contains_var(p1, p0->as_var()) &&
                !term_contains_var(other_side, p0->as_var()) &&
                dag_size(other_side) + dag_size(p1) <= max_rhs_dag) {
                out_var = p0->as_var();
                out_rhs = th.term(th.get_function(smtlib::PLUS, s2), other_side, p1);
                return true;
            }
            if (p1->is_variable() && target_ok(p1->as_var()) &&
                !term_contains_var(p0, p1->as_var()) &&
                !term_contains_var(other_side, p1->as_var()) &&
                dag_size(other_side) + dag_size(p0) <= max_rhs_dag) {
                out_var = p1->as_var();
                out_rhs = th.term(th.get_function(smtlib::MINUS, s2), p0, other_side);
                return true;
            }
        } else if (fn == smtlib::BVADD && rs->is_bitvec_sort()) {
            Sort* s2[2] = {rs, rs};
            FunctionSymbol* bvsub_f = th.get_function(smtlib::BVSUB, s2);
            if (p0->is_variable() && target_ok(p0->as_var()) &&
                !term_contains_var(p1, p0->as_var()) &&
                !term_contains_var(other_side, p0->as_var()) &&
                dag_size(other_side) + dag_size(p1) <= max_rhs_dag) {
                out_var = p0->as_var();
                out_rhs = th.term(bvsub_f, other_side, p1);
                return true;
            }
            if (p1->is_variable() && target_ok(p1->as_var()) &&
                !term_contains_var(p0, p1->as_var()) &&
                !term_contains_var(other_side, p1->as_var()) &&
                dag_size(other_side) + dag_size(p0) <= max_rhs_dag) {
                out_var = p1->as_var();
                out_rhs = th.term(bvsub_f, other_side, p0);
                return true;
            }
        } else if (fn == smtlib::BVSUB && rs->is_bitvec_sort()) {
            Sort* s2[2] = {rs, rs};
            if (p0->is_variable() && target_ok(p0->as_var()) &&
                !term_contains_var(p1, p0->as_var()) &&
                !term_contains_var(other_side, p0->as_var()) &&
                dag_size(other_side) + dag_size(p1) <= max_rhs_dag) {
                out_var = p0->as_var();
                out_rhs = th.term(th.get_function(smtlib::BVADD, s2), other_side, p1);
                return true;
            }
            if (p1->is_variable() && target_ok(p1->as_var()) &&
                !term_contains_var(p0, p1->as_var()) &&
                !term_contains_var(other_side, p1->as_var()) &&
                dag_size(other_side) + dag_size(p0) <= max_rhs_dag) {
                out_var = p1->as_var();
                out_rhs = th.term(th.get_function(smtlib::BVSUB, s2), p0, other_side);
                return true;
            }
        }
        return false;
    };

    return try_invert_side(lhs, rhs) || try_invert_side(rhs, lhs);
}

// Fast batched equality elimination of non-keep variables on a conjunction formula.
// Avoids O(N^2) full-formula re-simplification inside the loop by accumulating an acyclic
// substitution map and applying it in bulk.
Term* eq_elim_non_keep(Theory& th, Term* formula,
                       const std::unordered_set<TermVariable*>& keep,
                       bool& out_exact,
                       const TimeoutHandler* timeout = nullptr) {
    out_exact = false;
    if (!formula) {
        out_exact = true;
        return th.true_term();
    }

    // Fast path: already pure over `keep`
    bool has_non_keep = false;
    for (TermVariable* fv : formula->free_vars()) {
        if (!keep.count(fv)) {
            has_non_keep = true;
            break;
        }
    }
    if (!has_non_keep) {
        out_exact = true;
        return formula;
    }

    std::vector<Term*> conjs;
    flatten_conjunction(formula, conjs);

    const bool big_formula = (conjs.size() > 128 || dag_size(formula) > 4000);
    const size_t max_rhs_dag = big_formula ? 24u : 128u;
    const uint32_t max_passes = big_formula ? 4u : 12u;

    auto is_potential_def_atom = [](Term* c) -> bool {
        if (!c) return false;
        if (c->is_variable()) return c->sort()->real_sort()->is_bool_sort();
        if (!c->is_application()) return false;
        std::string_view fn = c->as_app()->function()->name();
        if (fn == smtlib::EQUALS && c->as_app()->num_params() == 2) return true;
        if (fn == smtlib::NOT && c->as_app()->num_params() == 1) {
            Term* in = c->as_app()->param(0);
            if (in->is_variable()) return in->sort()->real_sort()->is_bool_sort();
            return in->is_application() && in->as_app()->function()->name() == smtlib::EQUALS &&
                   in->as_app()->num_params() == 2 &&
                   in->as_app()->param(0)->sort()->real_sort()->is_bool_sort();
        }
        return false;
    };

    std::unordered_map<TermVariable*, Term*> subst;
    std::vector<bool> consumed(conjs.size(), false);
    auto is_elim_candidate = [&](TermVariable* v) -> bool {
        return !keep.count(v) && !subst.count(v);
    };

    for (uint32_t pass = 0; pass < max_passes && !is_timed_out(timeout); ++pass) {
        bool found_any = false;
        for (size_t i = 0; i < conjs.size(); ++i) {
            if (consumed[i]) continue;
            Term* c = conjs[i];
            if (!c || c == th.true_term()) {
                consumed[i] = true;
                continue;
            }
            if (!is_potential_def_atom(c)) continue;
            Term* cur = subst.empty() ? c : substitute_term(th, c, subst);
            TermVariable* ev = nullptr;
            Term* repl = nullptr;
            if (try_solve_atom_for_var(th, cur, is_elim_candidate, ev, repl, max_rhs_dag)) {
                // Ensure composing `ev -> repl` won't blow up existing RHS DAGs
                bool too_big = false;
                std::unordered_map<TermVariable*, Term*> step{{ev, repl}};
                std::vector<std::pair<TermVariable*, Term*>> updates;
                for (const auto& [k, v] : subst) {
                    if (term_contains_var(v, ev)) {
                        Term* nv = substitute_term(th, v, step);
                        if (dag_size(nv) > max_rhs_dag * 2) {
                            too_big = true;
                            break;
                        }
                        updates.emplace_back(k, nv);
                    }
                }
                if (too_big) continue;
                consumed[i] = true;
                for (const auto& [k, nv] : updates) subst[k] = nv;
                subst[ev] = repl;
                found_any = true;
            }
        }
        if (!found_any) break;
    }

    Term* res = formula;
    if (!subst.empty()) {
        std::vector<Term*> rem;
        rem.reserve(conjs.size());
        for (size_t i = 0; i < conjs.size(); ++i) {
            if (consumed[i] || !conjs[i] || conjs[i] == th.true_term()) continue;
            rem.push_back(substitute_term(th, conjs[i], subst));
        }
        Term* raw = mk_conj(th, rem);
        res = big_formula ? raw : simplify_chc_term(th, raw);
    }

    out_exact = true;
    for (TermVariable* fv : res->free_vars()) {
        if (!keep.count(fv)) {
            out_exact = false;
            break;
        }
    }
    return res;
}


} // namespace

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
// Linear-Size Partition-Local Flattening & Clean Craig Interpolation
// =========================================================================

namespace {

// Eliminates ALL non-Bool term-level `ite(c, t, e)` and constant-divisor `(div a k)` / `(mod a k)`
// in O(DAG size) time by introducing strictly partition-local fresh variables (`prefix_ite_*`,
// `prefix_div_*`) with exact defining side constraints.
// Guarantees zero leaked internal `@ite.*` / `@div.*` / `@mod.*` symbols in ProofInterp!
Term* flatten_for_interp(Theory& th, Term* root, std::string_view prefix,
                         const TimeoutHandler* timeout = nullptr) {
    if (!root) return nullptr;
    Term* norm = normalize_arith_terms(th, root, timeout);

    std::vector<Term*> side_conjs;
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> memo;
    std::unordered_map<Term*, TermVariable*, TermPtrHash, TermPtrEq> ite_var_map;

    struct DivKey {
        Term* dividend;
        BigInt divisor;
        bool operator==(const DivKey& o) const noexcept {
            return dividend == o.dividend && divisor == o.divisor;
        }
    };
    struct DivKeyHash {
        size_t operator()(const DivKey& k) const noexcept {
            return std::hash<const void*>{}(k.dividend) ^
                   (std::hash<std::string>{}(k.divisor.to_string()) * 1315423911ULL);
        }
    };
    std::unordered_map<DivKey, TermVariable*, DivKeyHash> div_var_map;
    uint32_t fresh_id = 0;

    std::function<Term*(Term*)> go = [&](Term* t) -> Term* {
        if (!t) return nullptr;
        if (auto it = memo.find(t); it != memo.end()) return it->second;
        if (is_timed_out(timeout)) return t;

        Term* res = t;
        if (t->is_application()) {
            auto* app = t->as_app();
            FunctionSymbol* fs = app->function();
            std::string_view nm = fs->name();

            // Rewrite all children first (memoized bottom-up)
            std::vector<Term*> nps;
            nps.reserve(app->num_params());
            bool changed = false;
            for (Term* p : app->parameters()) {
                Term* np = go(p);
                if (np != p) changed = true;
                nps.push_back(np);
            }

            if (nm == smtlib::ITE && nps.size() == 3 && !t->sort()->real_sort()->is_bool_sort()) {
                Term* rewritten_ite = changed ? th.mk_ite(nps[0], nps[1], nps[2]) : t;
                auto it_v = ite_var_map.find(rewritten_ite);
                TermVariable* v = nullptr;
                if (it_v != ite_var_map.end()) {
                    v = it_v->second;
                } else {
                    v = th.create_fresh_term_variable(
                        std::string(prefix) + "_ite_" + std::to_string(fresh_id++), t->sort());
                    ite_var_map[rewritten_ite] = v;
                    side_conjs.push_back(th.mk_implies(nps[0], th.mk_eq(v, nps[1])));
                    side_conjs.push_back(th.mk_implies(th.mk_not(nps[0]), th.mk_eq(v, nps[2])));
                }
                res = v;
            } else if ((nm == smtlib::DIV || nm == smtlib::MOD) && nps.size() == 2 &&
                       t->sort()->real_sort()->is_int_sort()) {
                BigInt k;
                if (extract_pos_int_const(nps[1], k)) {
                    DivKey key{nps[0], k};
                    TermVariable* q = nullptr;
                    if (auto dit = div_var_map.find(key); dit != div_var_map.end()) {
                        q = dit->second;
                    } else {
                        Sort* is = th.int_sort();
                        Sort* i2[2] = {is, is};
                        q = th.create_fresh_term_variable(
                            std::string(prefix) + "_div_" + std::to_string(fresh_id++), is);
                        div_var_map[key] = q;
                        Term* k_t = th.numeral(k, is);
                        Term* km1_t = th.numeral(k - BigInt(1), is);
                        Term* kq = th.term(th.get_function(smtlib::MUL, i2), k_t, q);
                        Term* kq_hi = th.term(th.get_function(smtlib::PLUS, i2), kq, km1_t);
                        FunctionSymbol* leq = th.get_function(smtlib::LEQ, i2);
                        side_conjs.push_back(th.term(leq, kq, nps[0]));
                        side_conjs.push_back(th.term(leq, nps[0], kq_hi));
                    }
                    if (nm == smtlib::DIV) {
                        res = q;
                    } else {
                        Sort* is = th.int_sort();
                        Sort* i2[2] = {is, is};
                        Term* kq = th.term(th.get_function(smtlib::MUL, i2), th.numeral(k, is), q);
                        res = th.term(th.get_function(smtlib::MINUS, i2), nps[0], kq);
                    }
                } else if (changed) {
                    res = th.term(fs, nps);
                }
            } else if (changed) {
                res = th.term(fs, nps);
            }
        } else if (t->is_annotated()) {
            res = go(t->as_annot()->subterm());
        }
        memo[t] = res;
        return res;
    };

    Term* body = go(norm);
    if (side_conjs.empty()) return body;
    side_conjs.push_back(body);
    return mk_conj(th, side_conjs);
}

// Rewrite Int/Real equalities `(= a b)` into `(and (<= a b) (<= b a))` for crisp Farkas proofs.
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

// Shadow interface variables occurring in `b` with strictly B-local shadow copies.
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


} // namespace

Term* simplify_disj_subsumption(Theory& th,
                                std::vector<Term*> disjs,
                                const TimeoutHandler* timeout,
                                const std::string& sat_solver) {
    if (disjs.size() <= 1) return simplify_chc_term(th, mk_disj(th, disjs));
    std::vector<bool> keep(disjs.size(), true);
    ScopedSliceTimeout tmo(timeout, 100);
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


namespace {

Term* simplify_conj_redundant(Theory& th,
                              Term* formula,
                              const TimeoutHandler* timeout,
                              const std::string& sat_solver) {
    std::vector<Term*> raw;
    flatten_conjunction(formula, raw);
    if (raw.size() <= 1 || raw.size() > 10) return formula;
    std::vector<Term*> kept;
    kept.reserve(raw.size());
    ScopedSliceTimeout tmo(timeout, 80);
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

// Expand a compact formula with small top-level disjunctions / guarded implications
// into at most `max_branches` pure conjunctive branches.
bool expand_small_dnf(Theory& th, Term* formula, size_t max_branches, std::vector<Term*>& out) {
    out.clear();
    if (!formula) return false;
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
            } else if (branch_lists.size() * opts.size() > max_branches) {
                for (auto& bl : branch_lists) bl.push_back(c);
            } else {
                std::vector<std::vector<Term*>> nxt;
                nxt.reserve(branch_lists.size() * opts.size());
                for (const auto& bl : branch_lists) {
                    for (Term* o : opts) {
                        auto copy = bl;
                        flatten_conjunction(o, copy);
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


// Collect unique Boolean/theory leaf atoms appearing in a formula DAG (capped at `max_atoms`).
bool collect_formula_atoms(Term* root,
                           std::vector<Term*>& out_atoms,
                           size_t max_atoms = 96) {
    out_atoms.clear();
    if (!root) return true;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> vis;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_atoms;
    std::vector<Term*> stk{root};
    while (!stk.empty()) {
        Term* t = strip_annotations(stk.back());
        stk.pop_back();
        if (!t || !vis.insert(t).second) continue;
        if (t->is_constant()) continue;
        if (t->is_variable()) {
            if (t->sort()->real_sort()->is_bool_sort() && seen_atoms.insert(t).second) {
                out_atoms.push_back(t);
                if (out_atoms.size() > max_atoms) return false;
            }
            continue;
        }
        if (t->is_application()) {
            auto* app = t->as_app();
            std::string_view nm = app->function()->name();
            bool bool_conn = (nm == smtlib::AND || nm == smtlib::OR || nm == smtlib::NOT ||
                              nm == smtlib::IMPLIES || nm == smtlib::XOR ||
                              (nm == smtlib::ITE && t->sort()->real_sort()->is_bool_sort()) ||
                              (nm == smtlib::EQUALS && app->num_params() == 2 &&
                               app->param(0)->sort()->real_sort()->is_bool_sort()));
            if (bool_conn) {
                for (Term* p : app->parameters()) stk.push_back(p);
            } else if (t->sort()->real_sort()->is_bool_sort()) {
                if (seen_atoms.insert(t).second) {
                    out_atoms.push_back(t);
                    if (out_atoms.size() > max_atoms) return false;
                }
            }
        }
    }
    return true;
}

// Context-aware top-down Boolean DAG simplifier tailored to collapse Pudlák resolution diamonds
// `(or (and p X) (and (not p) Y))` and redundant literal paths in shared-DAG interpolants!
Term* simplify_bool_dag_context(Theory& th, Term* root, const TimeoutHandler* timeout = nullptr) {
    if (!root || root->is_constant() || root->is_variable()) return root;
    std::unordered_map<Term*, bool, TermPtrHash, TermPtrEq> env;
    size_t budget = 16384;

    auto strip_neg = [&](Term* t, bool& pos) -> Term* {
        pos = true;
        while (t && t->is_application() && t->as_app()->function()->name() == smtlib::NOT &&
               t->as_app()->num_params() == 1) {
            pos = !pos;
            t = t->as_app()->param(0);
        }
        return t;
    };

    auto lookup_env = [&](Term* t) -> int {
        bool pos = true;
        Term* atom = strip_neg(t, pos);
        if (!atom) return 0;
        if (auto it = env.find(atom); it != env.end()) {
            bool val = pos ? it->second : !it->second;
            return val ? 1 : -1;
        }
        return 0;
    };

    auto is_literal_atom = [&](Term* t) -> bool {
        bool pos = true;
        Term* atom = strip_neg(t, pos);
        if (!atom || atom->is_constant()) return false;
        if (atom->is_variable()) return true;
        if (!atom->is_application()) return false;
        std::string_view fn = atom->as_app()->function()->name();
        return fn != smtlib::AND && fn != smtlib::OR && fn != smtlib::IMPLIES &&
               fn != smtlib::XOR && fn != smtlib::ITE &&
               !(fn == smtlib::EQUALS && atom->as_app()->num_params() == 2 &&
                 atom->as_app()->param(0)->sort()->real_sort()->is_bool_sort());
    };

    std::function<Term*(Term*, uint32_t)> go = [&](Term* t, uint32_t depth) -> Term* {
        if (!t || t == th.true_term() || t == th.false_term()) return t;
        if (budget == 0 || depth > 24 || is_timed_out(timeout)) return t;
        --budget;

        int ev = lookup_env(t);
        if (ev == 1) return th.true_term();
        if (ev == -1) return th.false_term();
        if (!t->is_application()) return t;

        auto* app = t->as_app();
        std::string_view fn = app->function()->name();
        if (fn == smtlib::NOT && app->num_params() == 1) {
            Term* sub = go(app->param(0), depth + 1);
            if (sub == th.true_term()) return th.false_term();
            if (sub == th.false_term()) return th.true_term();
            return (sub == app->param(0)) ? t : th.mk_not(sub);
        }
        if (fn == smtlib::ITE && app->num_params() == 3 && t->sort()->real_sort()->is_bool_sort()) {
            Term* c = go(app->param(0), depth + 1);
            if (c == th.true_term()) return go(app->param(1), depth + 1);
            if (c == th.false_term()) return go(app->param(2), depth + 1);
            Term* a_res = nullptr;
            Term* b_res = nullptr;
            bool cpos = true;
            Term* catom = is_literal_atom(c) ? strip_neg(c, cpos) : nullptr;
            if (catom && !env.count(catom)) {
                env[catom] = cpos;
                a_res = go(app->param(1), depth + 1);
                env[catom] = !cpos;
                b_res = go(app->param(2), depth + 1);
                env.erase(catom);
            } else {
                a_res = go(app->param(1), depth + 1);
                b_res = go(app->param(2), depth + 1);
            }
            if (a_res == b_res) return a_res;
            if (a_res == th.true_term()) return th.mk_or(c, b_res);
            if (b_res == th.true_term()) return th.mk_or(th.mk_not(c), a_res);
            if (a_res == th.false_term()) return th.mk_and(th.mk_not(c), b_res);
            if (b_res == th.false_term()) return th.mk_and(c, a_res);
            return th.mk_ite(c, a_res, b_res);
        }
        if (fn == smtlib::AND) {
            std::vector<Term*> raw;
            flatten_conjunction(t, raw);
            std::vector<Term*> lits;
            std::vector<Term*> complex;
            for (Term* c : raw) {
                int cev = lookup_env(c);
                if (cev == -1) return th.false_term();
                if (cev == 1) continue;
                if (is_literal_atom(c)) lits.push_back(c);
                else complex.push_back(c);
            }
            std::vector<Term*> added_atoms;
            std::vector<Term*> out;
            std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen;
            for (Term* l : lits) {
                bool pos = true;
                Term* atom = strip_neg(l, pos);
                if (auto it = env.find(atom); it != env.end()) {
                    if (it->second != pos) {
                        for (Term* a : added_atoms) env.erase(a);
                        return th.false_term();
                    }
                    continue;
                }
                env[atom] = pos;
                added_atoms.push_back(atom);
                if (seen.insert(l).second) out.push_back(l);
            }
            bool unsat = false;
            for (Term* cx : complex) {
                Term* sc = go(cx, depth + 1);
                if (sc == th.false_term()) {
                    unsat = true;
                    break;
                }
                if (sc == th.true_term()) continue;
                if (seen.insert(sc).second) out.push_back(sc);
            }
            for (Term* a : added_atoms) env.erase(a);
            if (unsat) return th.false_term();
            return mk_conj(th, out);
        }
        if (fn == smtlib::OR) {
            std::vector<Term*> raw;
            flatten_disjunction(t, raw);

            // Detect binary Pudlák diamond `(or (and p X...) (and (not p) Y...))`!
            if (raw.size() == 2) {
                std::vector<Term*> c0, c1;
                flatten_conjunction(raw[0], c0);
                flatten_conjunction(raw[1], c1);
                Term* pivot_atom = nullptr;
                bool p0_pos = true;
                for (Term* a : c0) {
                    if (!is_literal_atom(a)) continue;
                    bool pa = true;
                    Term* at_a = strip_neg(a, pa);
                    for (Term* b : c1) {
                        if (!is_literal_atom(b)) continue;
                        bool pb = true;
                        Term* at_b = strip_neg(b, pb);
                        if (at_a == at_b && pa != pb && !env.count(at_a)) {
                            pivot_atom = at_a;
                            p0_pos = pa;
                            break;
                        }
                    }
                    if (pivot_atom) break;
                }
                if (pivot_atom) {
                    env[pivot_atom] = p0_pos;
                    Term* s0 = go(raw[0], depth + 1);
                    env[pivot_atom] = !p0_pos;
                    Term* s1 = go(raw[1], depth + 1);
                    env.erase(pivot_atom);
                    if (s0 == s1) return s0;
                    Term* p_lit = p0_pos ? pivot_atom : th.mk_not(pivot_atom);
                    if (s0 == th.true_term()) return th.mk_or(p_lit, s1);
                    if (s1 == th.true_term()) return th.mk_or(th.mk_not(p_lit), s0);
                    if (s0 == th.false_term()) return th.mk_and(th.mk_not(p_lit), s1);
                    if (s1 == th.false_term()) return th.mk_and(p_lit, s0);
                    return th.mk_or(th.mk_and(p_lit, s0), th.mk_and(th.mk_not(p_lit), s1));
                }
            }

            std::vector<Term*> lits;
            std::vector<Term*> complex;
            for (Term* d : raw) {
                int dev = lookup_env(d);
                if (dev == 1) return th.true_term();
                if (dev == -1) continue;
                if (is_literal_atom(d)) lits.push_back(d);
                else complex.push_back(d);
            }
            std::vector<Term*> added_atoms;
            std::vector<Term*> out;
            std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen;
            for (Term* l : lits) {
                bool pos = true;
                Term* atom = strip_neg(l, pos);
                if (auto it = env.find(atom); it != env.end()) {
                    if (it->second == pos) {
                        for (Term* a : added_atoms) env.erase(a);
                        return th.true_term();
                    }
                    continue;
                }
                // Under (or l ...), later disjuncts may assume !l!
                env[atom] = !pos;
                added_atoms.push_back(atom);
                if (seen.insert(l).second) out.push_back(l);
            }
            bool taut = false;
            for (Term* cx : complex) {
                Term* sc = go(cx, depth + 1);
                if (sc == th.true_term()) {
                    taut = true;
                    break;
                }
                if (sc == th.false_term()) continue;
                if (seen.insert(sc).second) out.push_back(sc);
            }
            for (Term* a : added_atoms) env.erase(a);
            if (taut) return th.true_term();
            return mk_disj(th, out);
        }
        return t;
    };

    Term* out = go(root, 0);
    return out ? simplify_chc_term(th, out) : root;
}

// Re-compress a shared-DAG formula `cand` (with huge unshared tree size) into a compact flat
// DNF or dual-CNF tree strictly separating `form_a` and `form_b` using ONLY the leaf atoms of `cand`.
// When called with `form_a = inv` and `form_b = !inv`, the result is 100% logically equivalent to `inv`!

} // namespace

Term* compress_via_atom_cover(Theory& th,
                              Term* form_a,
                              Term* form_b,
                              Term* cand,
                              const std::unordered_set<TermVariable*>& allowed,
                              const TimeoutHandler* timeout,
                              const std::string& sat_solver,
                              uint32_t max_cubes,
                              int64_t slice_ms) {
    if (!cand || is_timed_out(timeout)) return nullptr;
    // Fast structural context simplification first (often collapses Pudlák diamonds directly!)
    Term* ctx_s = simplify_bool_dag_context(th, cand, timeout);
    if (ctx_s && is_pure_over_vars(ctx_s, allowed) && bounded_tree_size(ctx_s, 20000) <= 20000) {
        return ctx_s;
    }
    if (ctx_s && dag_size(ctx_s) < dag_size(cand)) cand = ctx_s;
    std::vector<Term*> atoms;
    if (!collect_formula_atoms(cand, atoms, 96) || atoms.empty()) return nullptr;

    ScopedSliceTimeout tmo(timeout, compute_slice_ms(timeout, slice_ms, 40, 2));

    auto try_cover = [&](Term* pos_f, Term* neg_f, bool negate_out, int64_t sub_ms) -> Term* {
        if (is_timed_out(&tmo)) return nullptr;
        ScopedSliceTimeout stmo(&tmo, compute_slice_ms(&tmo, sub_ms, 30, 1));
        ChcWorkerSolver wa(th, WorkerMode::Standard, 0, &stmo, sat_solver);
        wa.assert_formula(pos_f);
        ChcWorkerSolver wb(th, WorkerMode::Standard, 0, &stmo, sat_solver);
        wb.assert_formula(neg_f);

        std::vector<Term*> disjs;
        for (uint32_t iter = 0; iter < max_cubes && !is_timed_out(&stmo); ++iter) {
            LBool ra = wa.check_sat();
            if (ra == LBool::UNSAT) {
                Term* raw = mk_disj(th, disjs);
                Term* res = simplify_chc_term(th, negate_out ? th.mk_not(raw) : raw);
                if (is_pure_over_vars(res, allowed) && bounded_tree_size(res, 24000) <= 24000) {
                    return res;
                }
                return nullptr;
            }
            if (ra != LBool::SAT) return nullptr;

            std::vector<Term*> lits;
            lits.reserve(atoms.size());
            std::vector<Term*> w_assumps;
            w_assumps.reserve(atoms.size());
            std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> w2o;
            for (Term* a : atoms) {
                Term* ev = wa.eval(a);
                Term* lit = nullptr;
                if (ev == th.true_term()) lit = a;
                else if (ev == th.false_term()) lit = th.mk_not(a);
                else return nullptr;
                lits.push_back(lit);
                Term* wl = wb.to_worker(lit);
                w_assumps.push_back(wl);
                w2o[wl] = lit;
            }
            if (wb.check_sat_assuming_worker(w_assumps) != LBool::UNSAT) return nullptr;
            auto core = wb.get_unsat_assumptions_worker();
            std::vector<Term*> kept;
            kept.reserve(core.size());
            for (Term* wc : core) {
                if (auto it = w2o.find(wc); it != w2o.end()) kept.push_back(it->second);
            }
            Term* cube = simplify_chc_term(th, mk_conj(th, kept));
            disjs.push_back(cube);
            wa.assert_formula(th.mk_not(cube));
        }
        return nullptr;
    };

    // 1. Try DNF cover (small disjunction of cubes)
    if (Term* dnf = try_cover(form_a, form_b, false, slice_ms / 2)) return dnf;
    // 2. Try Dual CNF cover (small conjunction of negated cubes)
    if (Term* cnf = try_cover(form_b, form_a, true, slice_ms / 2)) return cnf;
    return nullptr;
}


Term* compute_clean_interpolant(Theory& th,
                                Term* formula_a,
                                Term* formula_b,
                                const std::vector<TermVariable*>& iface,
                                ItpStrength strength,
                                const TimeoutHandler* timeout,
                                const std::string& sat_solver,
                                int64_t total_slice_ms,
                                bool require_small_tree) {
    if (is_timed_out(timeout)) return nullptr;
    ScopedSliceTimeout call_tmo(timeout, compute_slice_ms(timeout, total_slice_ms, 60, 2));
    std::unordered_set<TermVariable*> allowed(iface.begin(), iface.end());

    // Pre-flatten non-Bool ITEs and constant div/mod into clean partition-local variables!
    Term* flat_a = flatten_for_interp(th, formula_a, "ia", &call_tmo);
    Term* flat_b = flatten_for_interp(th, formula_b, "ib", &call_tmo);
    if (is_timed_out(&call_tmo)) return nullptr;

    // Single reusable verifier worker + automatic DAG-to-tree compression when shared DAG exceeds tree cap!
    auto verify_and_compress = [&](Term*& cand) -> bool {
        if (!cand || !is_pure_over_vars(cand, allowed)) return false;
        size_t cdag = dag_size(cand);
        if (cdag > 8192) return false;
        ScopedSliceTimeout vtmo(&call_tmo, compute_slice_ms(&call_tmo, 140, 35, 2));
        ChcWorkerSolver vw(th, WorkerMode::Standard, 0, &vtmo, sat_solver);
        vw.push(1);
        vw.assert_formula(flat_a);
        vw.assert_formula(th.mk_not(cand));
        LBool r1 = vw.check_sat();
        vw.pop(1);
        if (r1 != LBool::UNSAT) return false;
        vw.assert_formula(cand);
        vw.assert_formula(flat_b);
        if (vw.check_sat() != LBool::UNSAT) return false;

        if (bounded_tree_size(cand, 24000) > 24000) {
            if (Term* comp = compress_via_atom_cover(th, flat_a, flat_b, cand, allowed,
                                                     &call_tmo, sat_solver, 28, 120)) {
                cand = comp;
                return true;
            }
            // For intermediate queries, accept compact shared DAGs cleanly (SMT solvers are O(dag_size)!)
            if (require_small_tree || cdag > 2048) return false;
        }
        return true;
    };

    auto run_proof = [&](Term* a_in, Term* b_in, bool swap_dual, bool eq2leq,
                         bool shadow_other, int64_t sub_cap_ms) -> Term* {
        if (is_timed_out(&call_tmo)) return nullptr;
        ScopedSliceTimeout ptmo(&call_tmo, compute_slice_ms(&call_tmo, sub_cap_ms, 45, 2));
        try {
            Term* first_part = swap_dual ? b_in : a_in;
            Term* second_part = swap_dual ? a_in : b_in;
            Term* p1 = eq2leq ? arith_eq_to_leq(th, first_part) : first_part;
            Term* p2 = shadow_other ? shadow_b_formula(th, second_part, iface) : second_part;

            ChcWorkerSolver w(th, WorkerMode::ProofInterp, 0, &ptmo, sat_solver);
            Term* wa = w.assert_named(p1, "@a");
            Term* wb = w.assert_named(p2, "@b");
            if (w.check_sat() != LBool::UNSAT) return nullptr;
            Term* part[2] = {wa, wb};
            int starts[2] = {0, 0};
            auto itps = w.get_interpolants(part, starts);
            if (itps.size() != 1 || !itps[0]) return nullptr;
            Term* raw = swap_dual ? th.mk_not(itps[0]) : itps[0];
            Term* cand = simplify_chc_term(th, raw);
            if (is_pure_over_vars(cand, allowed)) return cand;
        } catch (const std::exception&) {
        }
        return nullptr;
    };

    const size_t a_dag = dag_size(flat_a);
    const size_t b_dag = dag_size(flat_b);
    size_t b_iface_cnt = 0;
    for (TermVariable* fv : flat_b->free_vars()) {
        if (allowed.count(fv)) ++b_iface_cnt;
    }
    const bool compact_a = (a_dag <= 320 && iface.size() <= 32);
    const bool shadow_b_ok = (b_iface_cnt <= 64 && b_dag <= 500);

    // 1. Primary ProofInterp attempts ordered by requested strength
    if (strength == ItpStrength::Strong) {
        if (compact_a && shadow_b_ok && !is_timed_out(&call_tmo)) {
            std::vector<Term*> dnf_branches;
            if (expand_small_dnf(th, flat_a, 6, dnf_branches)) {
                std::vector<Term*> sub_itps;
                sub_itps.reserve(dnf_branches.size());
                bool all_ok = true;
                for (Term* br : dnf_branches) {
                    if (is_timed_out(&call_tmo)) {
                        all_ok = false;
                        break;
                    }
                    Term* si = run_proof(br, flat_b, false, true, true, 120);
                    if (!si) si = run_proof(br, flat_b, false, false, false, 100);
                    if (!si) {
                        all_ok = false;
                        break;
                    }
                    si = simplify_conj_redundant(th, si, &call_tmo, sat_solver);
                    if (si != th.false_term()) sub_itps.push_back(si);
                }
                if (all_ok) {
                    Term* merged = sub_itps.empty()
                                       ? th.false_term()
                                       : simplify_disj_subsumption(th, std::move(sub_itps),
                                                                   &call_tmo, sat_solver);
                    if (verify_and_compress(merged)) return merged;
                }
            }
        }
        if (shadow_b_ok) {
            if (Term* c = run_proof(flat_a, flat_b, false, compact_a, true, 180)) {
                c = simplify_conj_redundant(th, c, &call_tmo, sat_solver);
                if (verify_and_compress(c)) return c;
            }
        }
        if (Term* c = run_proof(flat_a, flat_b, false, false, false, 180)) {
            c = simplify_conj_redundant(th, c, &call_tmo, sat_solver);
            if (verify_and_compress(c)) return c;
        }
        if (Term* c = run_proof(flat_a, flat_b, true, false, false, 160)) {
            c = simplify_conj_redundant(th, c, &call_tmo, sat_solver);
            if (verify_and_compress(c)) return c;
        }
    } else if (strength == ItpStrength::Weak) {
        if (Term* c = run_proof(flat_a, flat_b, true, false, false, 180)) {
            c = simplify_conj_redundant(th, c, &call_tmo, sat_solver);
            if (verify_and_compress(c)) return c;
        }
        if (Term* c = run_proof(flat_a, flat_b, false, false, false, 160)) {
            c = simplify_conj_redundant(th, c, &call_tmo, sat_solver);
            if (verify_and_compress(c)) return c;
        }
        if (shadow_b_ok) {
            if (Term* c = run_proof(flat_a, flat_b, false, compact_a, true, 140)) {
                c = simplify_conj_redundant(th, c, &call_tmo, sat_solver);
                if (verify_and_compress(c)) return c;
            }
        }
    } else {
        if (Term* c = run_proof(flat_a, flat_b, false, false, false, 180)) {
            c = simplify_conj_redundant(th, c, &call_tmo, sat_solver);
            if (verify_and_compress(c)) return c;
        }
        if (Term* c = run_proof(flat_a, flat_b, true, false, false, 160)) {
            c = simplify_conj_redundant(th, c, &call_tmo, sat_solver);
            if (verify_and_compress(c)) return c;
        }
        if (shadow_b_ok) {
            if (Term* c = run_proof(flat_a, flat_b, false, compact_a, true, 140)) {
                c = simplify_conj_redundant(th, c, &call_tmo, sat_solver);
                if (verify_and_compress(c)) return c;
            }
        }
    }

    // 2. Top-level disjunction split in A (when compact and <= 6 disjuncts)
    if (!is_timed_out(&call_tmo)) {
        std::vector<Term*> a_disjs;
        flatten_disjunction(flat_a, a_disjs);
        if (a_disjs.size() > 1 && a_disjs.size() <= 6) {
            std::vector<Term*> sub_itps;
            sub_itps.reserve(a_disjs.size());
            bool all_ok = true;
            for (Term* ai : a_disjs) {
                if (is_timed_out(&call_tmo)) {
                    all_ok = false;
                    break;
                }
                Term* si = run_proof(ai, flat_b, strength == ItpStrength::Weak, false,
                                     strength == ItpStrength::Strong && shadow_b_ok, 120);
                if (!si) si = run_proof(ai, flat_b, strength != ItpStrength::Weak, false, false, 100);
                if (!si) {
                    all_ok = false;
                    break;
                }
                sub_itps.push_back(simplify_conj_redundant(th, si, &call_tmo, sat_solver));
            }
            if (all_ok && !sub_itps.empty()) {
                Term* merged = simplify_disj_subsumption(th, std::move(sub_itps), &call_tmo, sat_solver);
                if (verify_and_compress(merged)) return merged;
            }
        }
    }

    // 3. Fast Pure UNSAT-Core Fallback (O(1) SMT call when B or A is already pure over `iface`)
    if (!is_timed_out(&call_tmo)) {
        auto try_pure_core = [&](Term* side_pure, Term* side_other, bool negate_result) -> Term* {
            if (!is_pure_over_vars(side_pure, allowed)) return nullptr;
            std::vector<Term*> raw_lits;
            flatten_conjunction(side_pure, raw_lits);
            std::vector<Term*> lits;
            lits.reserve(raw_lits.size());
            for (Term* l : raw_lits) {
                if (l && l != th.true_term()) lits.push_back(l);
            }
            if (lits.empty()) return nullptr;
            ScopedSliceTimeout ctmo(&call_tmo, compute_slice_ms(&call_tmo, 120, 35, 2));
            ChcWorkerSolver cw(th, WorkerMode::Standard, 0, &ctmo, sat_solver);
            cw.assert_formula(side_other);
            std::vector<Term*> w_assumps;
            w_assumps.reserve(lits.size());
            std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> w2o;
            for (Term* lit : lits) {
                Term* wl = cw.to_worker(lit);
                w_assumps.push_back(wl);
                w2o[wl] = lit;
            }
            if (cw.check_sat_assuming_worker(w_assumps) != LBool::UNSAT) return nullptr;
            auto core = cw.get_unsat_assumptions_worker();
            std::vector<Term*> kept;
            kept.reserve(core.size());
            for (Term* wc : core) {
                if (auto it = w2o.find(wc); it != w2o.end()) kept.push_back(it->second);
            }
            Term* conj = kept.empty() ? th.true_term() : mk_conj(th, kept);
            Term* cand = simplify_chc_term(th, negate_result ? th.mk_not(conj) : conj);
            if (is_pure_over_vars(cand, allowed) && dag_size(cand) <= 8192) return cand;
            return nullptr;
        };

        if (strength == ItpStrength::Weak) {
            if (Term* c = try_pure_core(formula_b, flat_a, true)) return c;
            if (Term* c = try_pure_core(formula_a, flat_b, false)) return c;
        } else {
            if (Term* c = try_pure_core(formula_a, flat_b, false)) return c;
            if (Term* c = try_pure_core(formula_b, flat_a, true)) return c;
        }
    }

    // 4. Exact equality-elimination projection of A onto iface
    if (!is_timed_out(&call_tmo)) {
        bool exact = false;
        Term* proj = eq_elim_non_keep(th, flat_a, allowed, exact, &call_tmo);
        if (exact && proj != th.true_term() && verify_and_compress(proj)) {
            return proj;
        }
    }

    // 5. Small-scale LRA QE only (strictly capped to prevent FM blowup)
    std::vector<TermVariable*> a_local;
    bool all_real = true;
    bool all_mbp_ok = true;
    for (TermVariable* fv : flat_a->free_vars()) {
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
        dag_size(flat_a) <= 64 && !term_contains_quantifier(flat_a) && !is_timed_out(&call_tmo)) {
        bool changed = false;
        Term* qe = mbp::eliminate_lra_quantifiers(th, th.exists(a_local, flat_a), changed);
        if (qe && !term_contains_quantifier(qe)) {
            Term* cand = simplify_chc_term(th, qe);
            if (verify_and_compress(cand)) return cand;
        }
    }

    // 6. Timeout-safe bounded MBP + UNSAT-core disjunctive cover
    if (all_mbp_ok && !term_contains_quantifier(flat_a) && !iface.empty() && !is_timed_out(&call_tmo)) {
        ScopedSliceTimeout mbp_tmo(&call_tmo, compute_slice_ms(&call_tmo, 160, 40, 1));
        ChcWorkerSolver wa(th, WorkerMode::Standard, 0, &mbp_tmo, sat_solver);
        wa.assert_formula(flat_a);
        ChcWorkerSolver wb(th, WorkerMode::Standard, 0, &mbp_tmo, sat_solver);
        wb.assert_formula(flat_b);

        std::vector<Term*> a_conjs;
        flatten_conjunction(flat_a, a_conjs);
        std::vector<Term*> elim_terms(a_local.begin(), a_local.end());
        std::vector<Term*> disjuncts;

        for (uint32_t iter = 0; iter < 6 && !is_timed_out(&mbp_tmo); ++iter) {
            LBool ra = wa.check_sat();
            if (ra == LBool::UNSAT) {
                Term* cand = simplify_chc_term(th, mk_disj(th, disjuncts));
                if (verify_and_compress(cand)) return cand;
                break;
            }
            if (ra != LBool::SAT) break;

            mbp::EvalFn eval_fn = [&](Term* t) -> Term* { return wa.eval(t); };
            Term* cube = nullptr;
            if (!elim_terms.empty()) {
                try {
                    Term* mp = mbp::generalize_model(th, eval_fn, a_conjs, elim_terms,
                                                     mbp::GenMode::PROJ_LOCAL, 6);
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
                std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> w2o;
                for (Term* lit : lits) {
                    Term* wl = wb.to_worker(lit);
                    w_assumps.push_back(wl);
                    w2o[wl] = lit;
                }
                LBool rb = wb.check_sat_assuming_worker(w_assumps);
                if (rb == LBool::UNSAT) {
                    auto core = wb.get_unsat_assumptions_worker();
                    wb.pop(1);
                    std::vector<Term*> shrunk;
                    for (Term* wc : core) {
                        if (auto it = w2o.find(wc); it != w2o.end()) shrunk.push_back(it->second);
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
// Compact Multi-Location LinearTS (Acyclic Helpers + Linear Chain Inlining)
// =========================================================================

namespace {

// Instantiate a VirtualClause with fresh variables so two virtual clauses never collide.
VirtualClause clone_virtual_fresh(Theory& th, const VirtualClause& vc, std::string_view pfx) {
    VirtualClause out;
    out.origins = vc.origins;
    std::unordered_map<TermVariable*, Term*> subst;
    auto map_term = [&](Term* t) -> Term* {
        if (!t) return nullptr;
        for (TermVariable* fv : t->free_vars()) {
            if (!subst.count(fv)) {
                subst[fv] = th.create_fresh_term_variable(pfx, fv->sort());
            }
        }
        return substitute_term(th, t, subst);
    };
    if (vc.body.has_value()) {
        RelApp nb;
        nb.rel_id = vc.body->rel_id;
        nb.args.reserve(vc.body->args.size());
        for (Term* a : vc.body->args) nb.args.push_back(map_term(a));
        out.body = std::move(nb);
    }
    if (vc.head.has_value()) {
        RelApp nh;
        nh.rel_id = vc.head->rel_id;
        nh.args.reserve(vc.head->args.size());
        for (Term* a : vc.head->args) nh.args.push_back(map_term(a));
        out.head = std::move(nh);
    }
    out.constraint = vc.constraint ? map_term(vc.constraint) : th.true_term();
    return out;
}

// Compose `c_in` (body_in => Q(h_args)) and `c_out` (Q(b_args) => head_out) by unifying `h_args = b_args`.
VirtualClause compose_linear_clauses(Theory& th,
                                     const VirtualClause& c_in_raw,
                                     const VirtualClause& c_out_raw,
                                     const TimeoutHandler* timeout) {
    VirtualClause c_in = clone_virtual_fresh(th, c_in_raw, "ci");
    VirtualClause c_out = clone_virtual_fresh(th, c_out_raw, "co");

    VirtualClause out;
    out.body = c_in.body;
    out.head = c_out.head;
    out.origins.reserve(c_in.origins.size() + c_out.origins.size());
    out.origins.insert(out.origins.end(), c_in.origins.begin(), c_in.origins.end());
    out.origins.insert(out.origins.end(), c_out.origins.begin(), c_out.origins.end());

    std::vector<Term*> parts;
    if (c_in.constraint && c_in.constraint != th.true_term()) parts.push_back(c_in.constraint);
    if (c_out.constraint && c_out.constraint != th.true_term()) parts.push_back(c_out.constraint);

    const auto& ha = c_in.head->args;
    const auto& ba = c_out.body->args;
    const size_t n = std::min(ha.size(), ba.size());
    for (size_t i = 0; i < n; ++i) {
        parts.push_back(th.mk_eq(ha[i], ba[i]));
    }

    // Keep all variables appearing in out.body and out.head, eliminate intermediate Q vars!
    std::unordered_set<TermVariable*> keep;
    if (out.body.has_value()) {
        for (Term* a : out.body->args) {
            for (TermVariable* fv : a->free_vars()) keep.insert(fv);
        }
    }
    if (out.head.has_value()) {
        for (Term* a : out.head->args) {
            for (TermVariable* fv : a->free_vars()) keep.insert(fv);
        }
    }
    bool exact = false;
    Term* raw = simplify_chc_term(th, mk_conj(th, parts));
    out.constraint = eq_elim_non_keep(th, raw, keep, exact, timeout);
    return out;
}


} // namespace

std::vector<TermVariable*> LinearTS::make_fresh_state(std::string_view prefix) const {
    std::vector<TermVariable*> out;
    out.reserve(x.size());
    for (size_t i = 0; i < x.size(); ++i) {
        out.push_back(th->create_fresh_term_variable(
            std::string(prefix) + "_" + std::to_string(i), x[i]->sort()));
    }
    return out;
}

Term* LinearTS::loc_eq_formula(uint32_t active_idx, const std::vector<TermVariable*>& st) const {
    if (loc_enc == LocEncoding::None) return th->true_term();
    if (loc_enc == LocEncoding::IntLoc) {
        return th->mk_eq(st[0], th->numeral(static_cast<int64_t>(active_idx), th->int_sort()));
    }
    if (loc_enc == LocEncoding::RealLoc) {
        return th->mk_eq(st[0], th->constant(Rational::value_of(static_cast<int64_t>(active_idx)),
                                             th->real_sort()));
    }
    std::vector<Term*> bits;
    bits.reserve(loc_var_count);
    for (uint32_t b = 0; b < loc_var_count; ++b) {
        bool bit = ((active_idx >> b) & 1u) != 0;
        bits.push_back(bit ? static_cast<Term*>(st[b]) : th->mk_not(st[b]));
    }
    return mk_conj(*th, bits);
}

Term* LinearTS::loc_domain_formula(const std::vector<TermVariable*>& st) const {
    if (loc_enc == LocEncoding::IntLoc) {
        Sort* is = th->int_sort();
        Sort* i2[2] = {is, is};
        FunctionSymbol* leq = th->get_function(smtlib::LEQ, i2);
        Term* lo = th->term(leq, th->numeral(0, is), st[0]);
        Term* hi = th->term(leq, st[0],
                            th->numeral(static_cast<int64_t>(active_rels.size() - 1), is));
        return th->mk_and(lo, hi);
    }
    if (loc_enc == LocEncoding::RealLoc) {
        Sort* rs = th->real_sort();
        Sort* r2[2] = {rs, rs};
        FunctionSymbol* leq = th->get_function(smtlib::LEQ, r2);
        Term* lo = th->term(leq, th->constant(Rational::zero(), rs), st[0]);
        Term* hi = th->term(
            leq, st[0],
            th->constant(Rational::value_of(static_cast<int64_t>(active_rels.size() - 1)), rs));
        return th->mk_and(lo, hi);
    }
    return th->true_term();
}

Term* LinearTS::instantiate_init(const std::vector<TermVariable*>& st,
                       std::vector<Term*>* out_selectors,
                       std::string_view prefix) const {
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

Term* LinearTS::instantiate_trans(const std::vector<TermVariable*>& st,
                        const std::vector<TermVariable*>& st_next,
                        std::vector<Term*>* out_selectors,
                        std::string_view prefix) const {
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

Term* LinearTS::instantiate_bad(const std::vector<TermVariable*>& st,
                      std::vector<Term*>* out_selectors,
                      std::string_view prefix) const {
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

Term* LinearTS::instantiate_bad_qf(const std::vector<TermVariable*>& st) const {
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

Term* LinearTS::lift_rel_pred(uint32_t rel_id, Term* rel_pred) const {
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
    if (!use_loc()) return mapped;
    return simplify_chc_term(*th, th->mk_implies(loc_eq_formula(aidx, x), mapped));
}

// Reconstruct exact invariants for all inlined linear chain relations (LIFO)
// and all inlined acyclic helpers!
bool LinearTS::reconstruct_inlined_relations(ChcSolution& sol,
                                   const TimeoutHandler* timeout,
                                   const std::string& sat_solver) const {
    Theory& t = *th;

    // 1. LIFO reconstruction of inlined linear chain relations
    for (auto it = linear_inline_stack.rbegin(); it != linear_inline_stack.rend(); ++it) {
        if (is_timed_out(timeout)) return false;
        const LinearInlineRec& rec = *it;
        const RelSym& qr = prob->rels[rec.rel_id];
        std::unordered_set<TermVariable*> q_set(qr.canonical_params.begin(),
                                                qr.canonical_params.end());

        // 1a. Try exact Weakest Precondition (all outgoing edges exact WP -> O(1), works for BV too!)
        bool wp_ok = !rec.out_clauses.empty();
        std::vector<Term*> wp_conjs;
        for (const VirtualClause& oc_raw : rec.out_clauses) {
            VirtualClause oc = clone_virtual_fresh(t, oc_raw, "rwp");
            std::vector<Term*> neg_parts;
            if (oc.constraint && oc.constraint != t.true_term()) neg_parts.push_back(oc.constraint);
            for (size_t j = 0; j < qr.arity() && j < oc.body->args.size(); ++j) {
                neg_parts.push_back(t.mk_eq(qr.canonical_params[j], oc.body->args[j]));
            }
            if (oc.head.has_value()) {
                Term* h_inv = sol.substitute_app(t, *prob, *oc.head);
                neg_parts.push_back(t.mk_not(h_inv));
            }
            bool exact = false;
            Term* neg_bad = eq_elim_non_keep(t, simplify_chc_term(t, mk_conj(t, neg_parts)),
                                             q_set, exact, timeout);
            if (!exact) {
                wp_ok = false;
                break;
            }
            wp_conjs.push_back(simplify_chc_term(t, t.mk_not(neg_bad)));
        }
        if (wp_ok) {
            Term* iq = simplify_chc_term(t, mk_conj(t, wp_conjs));
            if (is_pure_over_vars(iq, q_set)) {
                sol.set(qr.id, qr.fn, qr.canonical_params, iq);
                continue;
            }
        }

        // 1b. Try exact Strongest Postcondition (all incoming edges exact SP -> O(1), works for BV too!)
        bool sp_ok = !rec.in_clauses.empty();
        std::vector<Term*> sp_disjs;
        for (const VirtualClause& ic_raw : rec.in_clauses) {
            VirtualClause ic = clone_virtual_fresh(t, ic_raw, "rsp");
            std::vector<Term*> pos_parts;
            if (ic.constraint && ic.constraint != t.true_term()) pos_parts.push_back(ic.constraint);
            if (ic.body.has_value()) {
                pos_parts.push_back(sol.substitute_app(t, *prob, *ic.body));
            }
            for (size_t j = 0; j < qr.arity() && j < ic.head->args.size(); ++j) {
                pos_parts.push_back(t.mk_eq(qr.canonical_params[j], ic.head->args[j]));
            }
            bool exact = false;
            Term* sp = eq_elim_non_keep(t, simplify_chc_term(t, mk_conj(t, pos_parts)),
                                        q_set, exact, timeout);
            if (!exact) {
                sp_ok = false;
                break;
            }
            sp_disjs.push_back(sp);
        }
        if (sp_ok) {
            Term* iq = simplify_chc_term(t, mk_disj(t, sp_disjs));
            if (is_pure_over_vars(iq, q_set)) {
                sol.set(qr.id, qr.fn, qr.canonical_params, iq);
                continue;
            }
        }

        // 1c. General Craig interpolant between incoming SP (A) and outgoing negated WP (B)
        if (pure_bv || prob->has_bv()) return false;
        std::vector<Term*> a_disjs;
        for (const VirtualClause& ic_raw : rec.in_clauses) {
            VirtualClause ic = clone_virtual_fresh(t, ic_raw, "ria");
            std::vector<Term*> p;
            if (ic.constraint && ic.constraint != t.true_term()) p.push_back(ic.constraint);
            if (ic.body.has_value()) p.push_back(sol.substitute_app(t, *prob, *ic.body));
            for (size_t j = 0; j < qr.arity() && j < ic.head->args.size(); ++j) {
                p.push_back(t.mk_eq(qr.canonical_params[j], ic.head->args[j]));
            }
            a_disjs.push_back(simplify_chc_term(t, mk_conj(t, p)));
        }
        std::vector<Term*> b_disjs;
        for (const VirtualClause& oc_raw : rec.out_clauses) {
            VirtualClause oc = clone_virtual_fresh(t, oc_raw, "rib");
            std::vector<Term*> p;
            if (oc.constraint && oc.constraint != t.true_term()) p.push_back(oc.constraint);
            for (size_t j = 0; j < qr.arity() && j < oc.body->args.size(); ++j) {
                p.push_back(t.mk_eq(qr.canonical_params[j], oc.body->args[j]));
            }
            if (oc.head.has_value()) {
                p.push_back(t.mk_not(sol.substitute_app(t, *prob, *oc.head)));
            }
            b_disjs.push_back(simplify_chc_term(t, mk_conj(t, p)));
        }
        Term* form_a = simplify_chc_term(t, mk_disj(t, a_disjs));
        Term* form_b = simplify_chc_term(t, mk_disj(t, b_disjs));
        Term* itp = compute_clean_interpolant(t, form_a, form_b, qr.canonical_params,
                                              ItpStrength::Direct, timeout, sat_solver, 300);
        if (!itp) return false;
        sol.set(qr.id, qr.fn, qr.canonical_params, itp);
    }

    // 2. Reconstruct inlined acyclic helper relations!
    //    Pass 2a (bottom-up): every helper whose definition is already QF exact gets exact def!
    std::vector<size_t> pending_helpers;
    for (size_t hi = 0; hi < inlined_helpers.size(); ++hi) {
        const InlinedHelperRec& hr = inlined_helpers[hi];
        const RelSym& rs = prob->rels[hr.rel_id];
        if (hr.is_qf_exact && hr.formula) {
            sol.set(rs.id, rs.fn, rs.canonical_params, hr.formula);
        } else {
            pending_helpers.push_back(hi);
        }
    }
    //    Pass 2b (top-down for any non-QF helper with existential locals):
    //    Because callers are processed before callees, every head relation already has `sol[head]`.
    for (auto it = pending_helpers.rbegin(); it != pending_helpers.rend(); ++it) {
        if (is_timed_out(timeout)) return false;
        const InlinedHelperRec& hr = inlined_helpers[*it];
        const RelSym& rs = prob->rels[hr.rel_id];
        std::unordered_set<TermVariable*> h_set(rs.canonical_params.begin(),
                                                rs.canonical_params.end());
        // Build defining formula A from all original clauses in `def_clause_ids`
        std::vector<Term*> a_disjs;
        a_disjs.reserve(hr.def_clause_ids.size());
        bool all_br_exact = !hr.def_clause_ids.empty();
        for (uint32_t dcid : hr.def_clause_ids) {
            const HornClause& dc = prob->clauses[dcid];
            std::unordered_map<TermVariable*, Term*> dsub;
            auto fresh_d = [&](Term* term) -> Term* {
                if (!term) return t.true_term();
                for (TermVariable* fv : term->free_vars()) {
                    if (!dsub.count(fv)) dsub[fv] = t.create_fresh_term_variable("hd", fv->sort());
                }
                return substitute_term(t, term, dsub);
            };
            std::vector<Term*> a_parts;
            if (dc.constraint && dc.constraint != t.true_term()) {
                a_parts.push_back(fresh_d(dc.constraint));
            }
            for (const RelApp& ba : dc.body) {
                RelApp mapped_ba{ba.rel_id, {}};
                for (Term* arg : ba.args) mapped_ba.args.push_back(fresh_d(arg));
                if (sol.find(ba.rel_id)) {
                    a_parts.push_back(sol.substitute_app(t, *prob, mapped_ba));
                } else if (auto hit = rel_to_helper_idx.find(ba.rel_id);
                           hit != rel_to_helper_idx.end()) {
                    const InlinedHelperRec& ch = inlined_helpers[hit->second];
                    const RelSym& crs = prob->rels[ch.rel_id];
                    std::unordered_map<TermVariable*, Term*> csub;
                    for (size_t j = 0; j < crs.arity() && j < mapped_ba.args.size(); ++j) {
                        csub[crs.canonical_params[j]] = mapped_ba.args[j];
                    }
                    for (TermVariable* lv : ch.local_vars) {
                        csub[lv] = t.create_fresh_term_variable("hcl", lv->sort());
                    }
                    a_parts.push_back(substitute_term(t, ch.formula, csub));
                }
            }
            for (size_t j = 0; j < rs.arity() && j < dc.head->args.size(); ++j) {
                a_parts.push_back(t.mk_eq(rs.canonical_params[j], fresh_d(dc.head->args[j])));
            }
            bool br_exact = false;
            Term* br_elim = eq_elim_non_keep(t, simplify_chc_term(t, mk_conj(t, a_parts)),
                                             h_set, br_exact, timeout);
            if (!br_exact) all_br_exact = false;
            a_disjs.push_back(br_elim);
        }
        Term* form_a = simplify_chc_term(t, mk_disj(t, a_disjs));
        if (all_br_exact && is_pure_over_vars(form_a, h_set)) {
            sol.set(rs.id, rs.fn, rs.canonical_params, form_a);
            continue;
        }
        if (pure_bv || prob->has_bv()) return false;

        // Build B as disjunction of all call-site obligations where `hr.rel_id` appears in body
        std::vector<Term*> b_disjs;
        for (const HornClause& cc : prob->clauses) {
            for (size_t bi = 0; bi < cc.body.size(); ++bi) {
                if (cc.body[bi].rel_id != hr.rel_id) continue;
                std::unordered_map<TermVariable*, Term*> csub;
                auto fresh_c = [&](Term* term) -> Term* {
                    if (!term) return t.true_term();
                    for (TermVariable* fv : term->free_vars()) {
                        if (!csub.count(fv)) csub[fv] = t.create_fresh_term_variable("hc", fv->sort());
                    }
                    return substitute_term(t, term, csub);
                };
                std::vector<Term*> bp;
                if (cc.constraint && cc.constraint != t.true_term()) bp.push_back(fresh_c(cc.constraint));
                for (size_t j = 0; j < rs.arity() && j < cc.body[bi].args.size(); ++j) {
                    bp.push_back(t.mk_eq(rs.canonical_params[j], fresh_c(cc.body[bi].args[j])));
                }
                for (size_t bj = 0; bj < cc.body.size(); ++bj) {
                    if (bj == bi) continue;
                    RelApp mb{cc.body[bj].rel_id, {}};
                    for (Term* arg : cc.body[bj].args) mb.args.push_back(fresh_c(arg));
                    if (sol.find(mb.rel_id)) {
                        bp.push_back(sol.substitute_app(t, *prob, mb));
                    } else if (auto hit = rel_to_helper_idx.find(mb.rel_id);
                               hit != rel_to_helper_idx.end()) {
                        const InlinedHelperRec& sib = inlined_helpers[hit->second];
                        const RelSym& srs = prob->rels[sib.rel_id];
                        std::unordered_map<TermVariable*, Term*> ssub;
                        for (size_t j = 0; j < srs.arity() && j < mb.args.size(); ++j) {
                            ssub[srs.canonical_params[j]] = mb.args[j];
                        }
                        for (TermVariable* lv : sib.local_vars) {
                            ssub[lv] = t.create_fresh_term_variable("hsl", lv->sort());
                        }
                        bp.push_back(substitute_term(t, sib.formula, ssub));
                    }
                }
                if (cc.head.has_value()) {
                    RelApp mh{cc.head->rel_id, {}};
                    for (Term* arg : cc.head->args) mh.args.push_back(fresh_c(arg));
                    bp.push_back(t.mk_not(sol.substitute_app(t, *prob, mh)));
                }
                b_disjs.push_back(simplify_chc_term(t, mk_conj(t, bp)));
            }
        }
        if (b_disjs.empty()) {
            sol.set(rs.id, rs.fn, rs.canonical_params, t.true_term());
            continue;
        }
        Term* form_b = simplify_chc_term(t, mk_disj(t, b_disjs));
        Term* itp = compute_clean_interpolant(t, form_a, form_b, rs.canonical_params,
                                              ItpStrength::Strong, timeout, sat_solver, 300);
        if (!itp) return false;
        sol.set(rs.id, rs.fn, rs.canonical_params, itp);
    }
    return true;
}

std::optional<ChcSolution> LinearTS::build_solution(Term* ts_inv,
                                          const TimeoutHandler* timeout,
                                          const std::string& sat_solver) const {
    ChcSolution sol;
    for (const RelSym& r : prob->rels) {
        if (rel_to_helper_idx.count(r.id) || linear_inlined_rels.count(r.id)) continue;
        auto it = rel_to_active_idx.find(r.id);
        if (it == rel_to_active_idx.end()) {
            // !fwd_reachable or peeled 0-ary sink -> false; fwd_reachable && !bwd_reachable -> true!
            bool dead_safe_true = fwd_reachable_rels.count(r.id) &&
                                  !bwd_reachable_rels.count(r.id) &&
                                  !peeled_sink_rels.count(r.id);
            sol.set(r.id, r.fn, r.canonical_params,
                    dead_safe_true ? th->true_term() : th->false_term());
            continue;
        }
        const uint32_t aidx = it->second;
        std::unordered_map<TermVariable*, Term*> subst;
        subst.reserve(x.size() * 2 + 1);
        if (loc_enc == LocEncoding::IntLoc) {
            subst[x[0]] = th->numeral(static_cast<int64_t>(aidx), th->int_sort());
        } else if (loc_enc == LocEncoding::RealLoc) {
            subst[x[0]] = th->constant(Rational::value_of(static_cast<int64_t>(aidx)),
                                       th->real_sort());
        } else if (loc_enc == LocEncoding::BoolBits) {
            for (uint32_t b = 0; b < loc_var_count; ++b) {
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
        for (size_t s = loc_var_count; s < x.size(); ++s) {
            if (!slot_used[s]) {
                subst[x[s]] = default_const_for_sort(*th, x[s]->sort());
            }
        }
        Term* body = simplify_chc_term(*th, substitute_term(*th, ts_inv, subst));
        sol.set(r.id, r.fn, r.canonical_params, body);
    }
    if (!reconstruct_inlined_relations(sol, timeout, sat_solver)) {
        return std::nullopt;
    }
    return sol;
}

bool LinearTS::origin_is_deterministic(const CexOrigin& orig) {
    if (orig.branches.size() != 1) return false;
    for (const auto& sc : orig.branches[0].slot_children) {
        if (sc && !origin_is_deterministic(*sc)) return false;
    }
    return true;
}

bool LinearTS::emit_origin_step(ChcCounterexample& cex,
                             const CexOrigin& orig,
                             std::optional<uint32_t> linear_prev,
                             uint32_t& out_node_id,
                             size_t max_nodes) {
    if (cex.nodes.size() >= max_nodes || orig.branches.size() != 1) return false;
    const HelperBranchOrigin& br = orig.branches[0];
    std::vector<uint32_t> children;
    children.reserve(br.slot_children.size());
    for (const auto& sc : br.slot_children) {
        if (sc) {
            uint32_t cid = 0;
            if (!emit_origin_step(cex, *sc, std::nullopt, cid, max_nodes)) return false;
            children.push_back(cid);
        } else {
            if (!linear_prev.has_value()) return false;
            children.push_back(*linear_prev);
        }
    }
    if (cex.nodes.size() >= max_nodes) return false;
    CexNode node;
    node.id = static_cast<uint32_t>(cex.nodes.size());
    node.clause_id = br.orig_clause_id;
    node.children = std::move(children);
    out_node_id = node.id;
    cex.nodes.push_back(std::move(node));
    return true;
}

// Resolve a concrete derivation chain containing multi-clause acyclic helpers into a pure
// single-clause tree ChcCounterexample via one fast SAT query with per-branch selectors.
std::optional<ChcCounterexample> LinearTS::resolve_origin_chain_cex(
    const ChcProblem& prob,
    WorkerMode mode,
    const std::vector<CexOrigin>& all_steps,
    const TimeoutHandler* timeout,
    const std::string& sat_solver,
    size_t max_nodes) {
    if (all_steps.empty()) return std::nullopt;
    bool all_det = true;
    for (const CexOrigin& st : all_steps) {
        if (!origin_is_deterministic(st)) {
            all_det = false;
            break;
        }
    }
    if (all_det) {
        ChcCounterexample cex;
        cex.valid = true;
        std::optional<uint32_t> prev;
        for (const CexOrigin& step : all_steps) {
            uint32_t nid = 0;
            if (!emit_origin_step(cex, step, prev, nid, max_nodes)) return std::nullopt;
            prev = nid;
        }
        if (!prev.has_value()) return std::nullopt;
        cex.root = *prev;
        return cex;
    }

    // General path: encode multi-branch helper choices with Boolean selectors in 1 SMT call!
    Theory& t = *prob.th;
    struct EncNode {
        const CexOrigin* orig = nullptr;
        std::vector<Term*> branch_sels; // empty if single-branch
        std::vector<std::vector<std::unique_ptr<EncNode>>> branch_children;
    };

    uint32_t vctr = 0;
    auto mk_rel_vars = [&](uint32_t rid) -> std::vector<TermVariable*> {
        std::vector<TermVariable*> vs;
        const auto& sorts = prob.rels[rid].arg_sorts;
        vs.reserve(sorts.size());
        for (Sort* s : sorts) {
            vs.push_back(t.create_fresh_term_variable("cx_" + std::to_string(vctr++), s));
        }
        return vs;
    };

    std::function<Term*(const CexOrigin&,
                        const std::vector<TermVariable*>&,
                        const std::vector<TermVariable*>&,
                        EncNode&)>
        encode = [&](const CexOrigin& orig,
                     const std::vector<TermVariable*>& head_vars,
                     const std::vector<TermVariable*>& lin_prev_vars,
                     EncNode& out_enc) -> Term* {
        out_enc.orig = &orig;
        const size_t nb = orig.branches.size();
        out_enc.branch_children.resize(nb);
        if (nb > 1) out_enc.branch_sels.reserve(nb);

        std::vector<Term*> top_parts;
        for (size_t bi = 0; bi < nb; ++bi) {
            const HelperBranchOrigin& br = orig.branches[bi];
            const HornClause& c = prob.clauses[br.orig_clause_id];
            std::unordered_map<TermVariable*, Term*> csub;
            auto fresh_c = [&](Term* term) -> Term* {
                if (!term) return t.true_term();
                for (TermVariable* fv : term->free_vars()) {
                    if (!csub.count(fv)) {
                        csub[fv] = t.create_fresh_term_variable("cv_" + std::to_string(vctr++),
                                                                fv->sort());
                    }
                }
                return substitute_term(t, term, csub);
            };

            std::vector<Term*> bparts;
            if (c.constraint && c.constraint != t.true_term()) {
                bparts.push_back(fresh_c(c.constraint));
            }
            if (c.head.has_value()) {
                for (size_t j = 0; j < head_vars.size() && j < c.head->args.size(); ++j) {
                    bparts.push_back(t.mk_eq(head_vars[j], fresh_c(c.head->args[j])));
                }
            }
            out_enc.branch_children[bi].resize(br.slot_children.size());
            for (size_t sj = 0; sj < br.slot_children.size(); ++sj) {
                const RelApp& ba = c.body[sj];
                if (br.slot_children[sj]) {
                    auto ch_vars = mk_rel_vars(ba.rel_id);
                    for (size_t j = 0; j < ch_vars.size() && j < ba.args.size(); ++j) {
                        bparts.push_back(t.mk_eq(ch_vars[j], fresh_c(ba.args[j])));
                    }
                    out_enc.branch_children[bi][sj] = std::make_unique<EncNode>();
                    bparts.push_back(encode(*br.slot_children[sj], ch_vars, {},
                                            *out_enc.branch_children[bi][sj]));
                } else {
                    for (size_t j = 0; j < lin_prev_vars.size() && j < ba.args.size(); ++j) {
                        bparts.push_back(t.mk_eq(lin_prev_vars[j], fresh_c(ba.args[j])));
                    }
                }
            }
            Term* bf = mk_conj(t, bparts);
            if (nb == 1) {
                top_parts.push_back(bf);
            } else {
                Term* sel = t.create_fresh_term_variable("csel_" + std::to_string(vctr++),
                                                         t.bool_sort());
                out_enc.branch_sels.push_back(sel);
                top_parts.push_back(t.mk_implies(sel, bf));
            }
        }
        if (nb > 1) top_parts.push_back(mk_disj(t, out_enc.branch_sels));
        return mk_conj(t, top_parts);
    };

    ChcWorkerSolver w(t, mode, 0, timeout, sat_solver);
    std::vector<EncNode> step_encs(all_steps.size());
    std::vector<TermVariable*> prev_vars;
    for (size_t si = 0; si < all_steps.size(); ++si) {
        const CexOrigin& st = all_steps[si];
        if (st.branches.empty()) return std::nullopt;
        const HornClause& c0 = prob.clauses[st.branches[0].orig_clause_id];
        std::vector<TermVariable*> cur_vars;
        if (c0.head.has_value()) cur_vars = mk_rel_vars(c0.head->rel_id);
        w.assert_formula(encode(st, cur_vars, prev_vars, step_encs[si]));
        prev_vars = std::move(cur_vars);
    }
    if (w.check_sat() != LBool::SAT) return std::nullopt;

    ChcCounterexample cex;
    cex.valid = true;
    std::function<bool(const EncNode&, std::optional<uint32_t>, uint32_t&)> emit_enc =
        [&](const EncNode& en, std::optional<uint32_t> lin_prev, uint32_t& out_id) -> bool {
        if (cex.nodes.size() >= max_nodes) return false;
        size_t chosen = 0;
        if (!en.branch_sels.empty()) {
            for (size_t bi = 0; bi < en.branch_sels.size(); ++bi) {
                if (w.eval(en.branch_sels[bi]) == t.true_term()) {
                    chosen = bi;
                    break;
                }
            }
        }
        const HelperBranchOrigin& br = en.orig->branches[chosen];
        std::vector<uint32_t> children;
        children.reserve(br.slot_children.size());
        for (size_t sj = 0; sj < br.slot_children.size(); ++sj) {
            if (en.branch_children[chosen][sj]) {
                uint32_t cid = 0;
                if (!emit_enc(*en.branch_children[chosen][sj], std::nullopt, cid)) return false;
                children.push_back(cid);
            } else {
                if (!lin_prev.has_value()) return false;
                children.push_back(*lin_prev);
            }
        }
        if (cex.nodes.size() >= max_nodes) return false;
        CexNode node;
        node.id = static_cast<uint32_t>(cex.nodes.size());
        node.clause_id = br.orig_clause_id;
        node.children = std::move(children);
        out_id = node.id;
        cex.nodes.push_back(std::move(node));
        return true;
    };

    std::optional<uint32_t> prev;
    for (size_t si = 0; si < step_encs.size(); ++si) {
        uint32_t nid = 0;
        if (!emit_enc(step_encs[si], prev, nid)) return std::nullopt;
        prev = nid;
    }
    if (!prev.has_value()) return std::nullopt;
    cex.root = *prev;
    return cex;
}

std::optional<ChcCounterexample> LinearTS::build_cex(size_t fact_idx,
                                           const std::vector<size_t>& trans_indices,
                                           size_t bad_idx,
                                           const TimeoutHandler* timeout,
                                           const std::string& sat_solver) const {
    if (fact_idx >= facts.size() || bad_idx >= bads.size()) return std::nullopt;
    std::vector<CexOrigin> all_steps;
    all_steps.insert(all_steps.end(), facts[fact_idx].origins.begin(),
                     facts[fact_idx].origins.end());
    for (size_t tidx : trans_indices) {
        if (tidx >= trans.size()) return std::nullopt;
        all_steps.insert(all_steps.end(), trans[tidx].origins.begin(),
                         trans[tidx].origins.end());
    }
    all_steps.insert(all_steps.end(), bads[bad_idx].origins.begin(),
                     bads[bad_idx].origins.end());
    return resolve_origin_chain_cex(*prob, worker_mode(), all_steps, timeout, sat_solver);
}

// Attempt to extract exact piecewise-functional update branches from `trans`.
// Upgraded: supports up to `max_branches` (default 32), linear arithmetic & BV offset
// inversion (`x_i = xp_i + c`, `x_i = bvadd(c, xp_i)` -> `xp_i = bvsub(x_i, c)`),
// and Bool disequality inversion.
bool LinearTS::extract_functional_branches(std::vector<FunctionalBranch>& out_branches,
                                 size_t max_branches) const {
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
        std::vector<bool> used(conjs.size(), false);
        auto is_unbound_xp = [&](TermVariable* v) -> bool {
            return xp_set.count(v) && !xp_def.count(v);
        };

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
                Term* cur = xp_def.empty() ? c : substitute_term(*th, c, xp_def);
                TermVariable* ev = nullptr;
                Term* repl = nullptr;
                if (try_solve_atom_for_var(*th, cur, is_unbound_xp, ev, repl, 192)) {
                    Term* sub_e = xp_def.empty() ? repl : substitute_term(*th, repl, xp_def);
                    if (is_pure_over_vars(sub_e, x_set)) {
                        xp_def[ev] = simplify_chc_term(*th, sub_e);
                        used[ci] = true;
                        progress = true;
                        continue;
                    }
                }
            }
        }

        if (xp_def.size() != n) return false;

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

bool LinearTS::build(const ChcProblem& prob,
                  bool allow_bv,
                  bool inline_chains,
                  const TimeoutHandler* timeout,
                  const std::string& sat_solver,
                  LinearTS& out) {
    out = LinearTS{};
    out.prob = &prob;
    out.th = prob.th;
    out.allow_bv = allow_bv;
    Theory& th = *prob.th;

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

    // 1. No queries -> trivially SAT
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
        if (r != LBool::UNSAT) has_unknown_nullary_query = true;
    }
    if (has_unknown_nullary_query) {
        out.reject_reason = "unknown-nullary-query";
        return false;
    }

    const uint32_t num_rels = static_cast<uint32_t>(prob.rels.size());

    // 3. Acyclic Non-Recursive Helper Predicate Inlining (linearizes modular synchronous-dataflow CHCs!)
    std::vector<VirtualClause> vclauses;
    if (!prob.is_linear()) {
        if (!inline_chains) {
            out.reject_reason = "nonlinear-chc";
            return false;
        }
        // Build dependency graph (body rel -> head rel) and compute SCCs via Tarjan
        std::vector<std::vector<uint32_t>> dep(num_rels);
        std::vector<std::vector<uint32_t>> def_clauses(num_rels);
        std::vector<bool> self_loop(num_rels, false);
        for (const HornClause& c : prob.clauses) {
            if (c.head.has_value()) {
                uint32_t h = c.head->rel_id;
                def_clauses[h].push_back(c.id);
                for (const RelApp& b : c.body) {
                    dep[b.rel_id].push_back(h);
                    if (b.rel_id == h) self_loop[h] = true;
                }
            }
        }
        std::vector<int> idx(num_rels, -1), low(num_rels, 0), comp(num_rels, -1);
        std::vector<bool> on_stk(num_rels, false);
        std::vector<uint32_t> stk;
        int cur_idx = 0;
        std::vector<uint32_t> comp_size;
        std::function<void(uint32_t)> tarjan = [&](uint32_t u) {
            idx[u] = low[u] = cur_idx++;
            stk.push_back(u);
            on_stk[u] = true;
            for (uint32_t v : dep[u]) {
                if (idx[v] == -1) {
                    tarjan(v);
                    low[u] = std::min(low[u], low[v]);
                } else if (on_stk[v]) {
                    low[u] = std::min(low[u], idx[v]);
                }
            }
            if (low[u] == idx[u]) {
                uint32_t cid = static_cast<uint32_t>(comp_size.size());
                uint32_t sz = 0;
                while (true) {
                    uint32_t w = stk.back();
                    stk.pop_back();
                    on_stk[w] = false;
                    comp[w] = static_cast<int>(cid);
                    ++sz;
                    if (w == u) break;
                }
                comp_size.push_back(sz);
            }
        };
        for (uint32_t r = 0; r < num_rels; ++r) {
            if (idx[r] == -1) tarjan(r);
        }
        std::vector<bool> is_rec(num_rels, false);
        for (uint32_t r = 0; r < num_rels; ++r) {
            if (self_loop[r] || comp_size[comp[r]] > 1) is_rec[r] = true;
        }

        // Iteratively mark acyclic helpers (1..32 defining clauses) whose body atoms are all helpers!
        std::vector<bool> is_helper(num_rels, false);
        std::vector<uint32_t> helper_order;
        bool changed = true;
        while (changed) {
            changed = false;
            for (uint32_t r = 0; r < num_rels; ++r) {
                if (is_helper[r] || is_rec[r] || def_clauses[r].empty() ||
                    def_clauses[r].size() > 32) {
                    continue;
                }
                bool all_body_helpers = true;
                for (uint32_t dcid : def_clauses[r]) {
                    const HornClause& dc = prob.clauses[dcid];
                    for (const RelApp& b : dc.body) {
                        if (!is_helper[b.rel_id]) {
                            all_body_helpers = false;
                            break;
                        }
                    }
                    if (!all_body_helpers) break;
                }
                if (all_body_helpers) {
                    is_helper[r] = true;
                    helper_order.push_back(r);
                    changed = true;
                }
            }
        }

        // Build exact inlined definition for each helper (single- or multi-clause) bottom-up
        for (uint32_t h : helper_order) {
            if (is_timed_out(timeout)) {
                out.reject_reason = "timeout";
                return false;
            }
            const RelSym& hrs = prob.rels[h];
            std::unordered_set<TermVariable*> h_keep(hrs.canonical_params.begin(),
                                                     hrs.canonical_params.end());
            auto orig = std::make_shared<CexOrigin>();
            orig->branches.reserve(def_clauses[h].size());
            std::vector<Term*> br_formulas;
            br_formulas.reserve(def_clauses[h].size());
            bool helper_ok = true;
            bool all_br_exact = true;
            size_t total_br_dag = 0;

            for (uint32_t dcid : def_clauses[h]) {
                const HornClause& dc = prob.clauses[dcid];
                std::unordered_map<TermVariable*, Term*> csub;
                auto fresh_c = [&](Term* term) -> Term* {
                    if (!term) return th.true_term();
                    for (TermVariable* fv : term->free_vars()) {
                        if (!csub.count(fv)) {
                            csub[fv] = th.create_fresh_term_variable("hdef", fv->sort());
                        }
                    }
                    return substitute_term(th, term, csub);
                };

                std::vector<Term*> parts;
                if (dc.constraint && dc.constraint != th.true_term()) {
                    parts.push_back(fresh_c(dc.constraint));
                }
                HelperBranchOrigin br_orig;
                br_orig.orig_clause_id = dc.id;
                br_orig.slot_children.reserve(dc.body.size());

                for (const RelApp& ba : dc.body) {
                    auto hit = out.rel_to_helper_idx.find(ba.rel_id);
                    if (hit == out.rel_to_helper_idx.end()) {
                        helper_ok = false;
                        break;
                    }
                    const InlinedHelperRec& ch = out.inlined_helpers[hit->second];
                    const RelSym& crs = prob.rels[ch.rel_id];
                    std::unordered_map<TermVariable*, Term*> bsub;
                    bsub.reserve(crs.arity() + ch.local_vars.size() + 1);
                    for (size_t j = 0; j < crs.arity() && j < ba.args.size(); ++j) {
                        bsub[crs.canonical_params[j]] = fresh_c(ba.args[j]);
                    }
                    for (TermVariable* lv : ch.local_vars) {
                        bsub[lv] = th.create_fresh_term_variable("hl", lv->sort());
                    }
                    parts.push_back(substitute_term(th, ch.formula, bsub));
                    br_orig.slot_children.push_back(ch.origin);
                }
                if (!helper_ok) break;

                for (size_t j = 0; j < hrs.arity() && j < dc.head->args.size(); ++j) {
                    parts.push_back(th.mk_eq(hrs.canonical_params[j], fresh_c(dc.head->args[j])));
                }
                Term* raw = simplify_chc_term(th, mk_conj(th, parts));
                total_br_dag += dag_size(raw);
                if (total_br_dag > 30000) {
                    helper_ok = false;
                    break;
                }
                bool br_exact = false;
                Term* elim = eq_elim_non_keep(th, raw, h_keep, br_exact, timeout);
                if (!br_exact) all_br_exact = false;
                br_formulas.push_back(elim);
                orig->branches.push_back(std::move(br_orig));
            }
            if (!helper_ok || br_formulas.empty()) continue;
            if (!all_br_exact && (out.pure_bv || prob.has_bv())) continue;

            Term* merged = simplify_chc_term(th, mk_disj(th, br_formulas));
            if (dag_size(merged) > 30000) continue;

            InlinedHelperRec rec;
            rec.rel_id = h;
            rec.def_clause_ids = def_clauses[h];
            rec.formula = merged;
            rec.is_qf_exact = all_br_exact;
            for (TermVariable* fv : merged->free_vars()) {
                if (!h_keep.count(fv)) rec.local_vars.push_back(fv);
            }
            rec.origin = std::move(orig);
            out.rel_to_helper_idx[h] = out.inlined_helpers.size();
            out.inlined_helpers.push_back(std::move(rec));
        }

        // Rewrite all non-helper clauses into virtual linear clauses
        for (const HornClause& c : prob.clauses) {
            if (c.head.has_value() && out.rel_to_helper_idx.count(c.head->rel_id)) continue;
            if (c.is_query() && c.body.empty()) continue;

            std::unordered_map<TermVariable*, Term*> csub;
            auto fresh_c = [&](Term* term) -> Term* {
                if (!term) return th.true_term();
                for (TermVariable* fv : term->free_vars()) {
                    if (!csub.count(fv)) {
                        csub[fv] = th.create_fresh_term_variable("vc", fv->sort());
                    }
                }
                return substitute_term(th, term, csub);
            };

            VirtualClause vc;
            std::vector<Term*> parts;
            if (c.constraint && c.constraint != th.true_term()) {
                parts.push_back(fresh_c(c.constraint));
            }
            HelperBranchOrigin br_orig;
            br_orig.orig_clause_id = c.id;
            br_orig.slot_children.reserve(c.body.size());

            uint32_t non_helper_cnt = 0;
            for (const RelApp& ba : c.body) {
                if (auto hit = out.rel_to_helper_idx.find(ba.rel_id);
                    hit != out.rel_to_helper_idx.end()) {
                    const InlinedHelperRec& ch = out.inlined_helpers[hit->second];
                    const RelSym& crs = prob.rels[ch.rel_id];
                    std::unordered_map<TermVariable*, Term*> bsub;
                    bsub.reserve(crs.arity() + ch.local_vars.size() + 1);
                    for (size_t j = 0; j < crs.arity() && j < ba.args.size(); ++j) {
                        bsub[crs.canonical_params[j]] = fresh_c(ba.args[j]);
                    }
                    for (TermVariable* lv : ch.local_vars) {
                        bsub[lv] = th.create_fresh_term_variable("vhl", lv->sort());
                    }
                    parts.push_back(substitute_term(th, ch.formula, bsub));
                    br_orig.slot_children.push_back(ch.origin);
                } else {
                    ++non_helper_cnt;
                    if (non_helper_cnt > 1) {
                        out.reject_reason = "nonlinear-chc";
                        return false;
                    }
                    RelApp nb{ba.rel_id, {}};
                    nb.args.reserve(ba.args.size());
                    for (Term* arg : ba.args) nb.args.push_back(fresh_c(arg));
                    vc.body = std::move(nb);
                    br_orig.slot_children.push_back(nullptr);
                }
            }
            if (c.head.has_value()) {
                RelApp nh{c.head->rel_id, {}};
                nh.args.reserve(c.head->args.size());
                for (Term* arg : c.head->args) nh.args.push_back(fresh_c(arg));
                vc.head = std::move(nh);
            }

            std::unordered_set<TermVariable*> keep;
            if (vc.body.has_value()) {
                for (Term* a : vc.body->args)
                    for (TermVariable* fv : a->free_vars()) keep.insert(fv);
            }
            if (vc.head.has_value()) {
                for (Term* a : vc.head->args)
                    for (TermVariable* fv : a->free_vars()) keep.insert(fv);
            }
            Term* raw = simplify_chc_term(th, mk_conj(th, parts));
            if (dag_size(raw) > 35000) {
                out.reject_reason = "nonlinear-chc";
                return false;
            }
            bool exact = false;
            vc.constraint = eq_elim_non_keep(th, raw, keep, exact, timeout);
            CexOrigin orig;
            orig.branches.push_back(std::move(br_orig));
            vc.origins.push_back(std::move(orig));

            // Check if helper inlining created a 0-body query!
            if (!vc.head.has_value() && !vc.body.has_value()) {
                if (vc.constraint == th.false_term()) continue;
                ChcWorkerSolver qw(th, out.worker_mode(), 0, timeout, sat_solver);
                qw.assert_formula(vc.constraint);
                LBool qr = qw.check_sat();
                if (qr == LBool::SAT) {
                    if (auto cex = resolve_origin_chain_cex(
                            prob, out.worker_mode(), vc.origins, timeout, sat_solver)) {
                        out.trivial_unsat = true;
                        out.trivial_cex = std::move(*cex);
                        return true;
                    }
                }
                if (qr != LBool::UNSAT) {
                    out.reject_reason = "unknown-nullary-query";
                    return false;
                }
                continue;
            }
            vclauses.push_back(std::move(vc));
        }
    } else {
        // Input is already linear: lift directly to VirtualClauses
        vclauses.reserve(prob.clauses.size());
        for (const HornClause& c : prob.clauses) {
            if (c.is_query() && c.body.empty()) continue;
            VirtualClause vc;
            if (c.body.size() == 1) vc.body = c.body[0];
            vc.head = c.head;
            vc.constraint = c.constraint ? c.constraint : th.true_term();
            std::vector<std::shared_ptr<const CexOrigin>> ch;
            if (c.body.size() == 1) ch.push_back(nullptr);
            vc.origins.push_back(CexOrigin::single(c.id, std::move(ch)));
            vclauses.push_back(std::move(vc));
        }
    }

    // 4. Forward AND Backward Reachability Pruning!
    std::vector<bool> fwd(num_rels, false), bwd(num_rels, false);
    std::vector<std::vector<uint32_t>> adj_fwd(num_rels), adj_bwd(num_rels);
    std::vector<uint32_t> fq, bq;
    for (const VirtualClause& vc : vclauses) {
        if (!vc.body.has_value() && vc.head.has_value()) {
            uint32_t h = vc.head->rel_id;
            if (!fwd[h]) {
                fwd[h] = true;
                fq.push_back(h);
            }
        } else if (vc.body.has_value() && !vc.head.has_value()) {
            uint32_t b = vc.body->rel_id;
            if (!bwd[b]) {
                bwd[b] = true;
                bq.push_back(b);
            }
        } else if (vc.body.has_value() && vc.head.has_value()) {
            adj_fwd[vc.body->rel_id].push_back(vc.head->rel_id);
            adj_bwd[vc.head->rel_id].push_back(vc.body->rel_id);
        }
    }
    for (size_t i = 0; i < fq.size(); ++i) {
        for (uint32_t v : adj_fwd[fq[i]]) {
            if (!fwd[v]) {
                fwd[v] = true;
                fq.push_back(v);
            }
        }
    }
    for (size_t i = 0; i < bq.size(); ++i) {
        for (uint32_t u : adj_bwd[bq[i]]) {
            if (!bwd[u]) {
                bwd[u] = true;
                bq.push_back(u);
            }
        }
    }
    for (uint32_t r = 0; r < num_rels; ++r) {
        if (fwd[r]) out.fwd_reachable_rels.insert(r);
        if (bwd[r]) out.bwd_reachable_rels.insert(r);
    }

    std::vector<bool> live(num_rels, false);
    uint32_t live_count = 0;
    for (uint32_t r = 0; r < num_rels; ++r) {
        if (fwd[r] && bwd[r] && !out.rel_to_helper_idx.count(r)) {
            live[r] = true;
            ++live_count;
        }
    }
    if (live_count == 0) {
        // No path from any fact to any query!
        auto sol = out.build_solution(th.true_term(), timeout, sat_solver);
        if (sol.has_value()) {
            out.trivial_sat = true;
            out.trivial_solution = std::move(*sol);
            return true;
        }
        out.reject_reason = "trivial-reconstruct-failed";
        return false;
    }

    // Filter virtual clauses to live relations only
    {
        std::vector<VirtualClause> kept;
        kept.reserve(vclauses.size());
        for (VirtualClause& vc : vclauses) {
            if (vc.body.has_value() && !live[vc.body->rel_id]) continue;
            if (vc.head.has_value() && !live[vc.head->rel_id]) continue;
            kept.push_back(std::move(vc));
        }
        vclauses = std::move(kept);
    }

    // 5. Peel 0-ary pure query sinks (e.g. `inv(...) /\ bad => fail`, `fail => false`)
    std::vector<bool> has_fact(num_rels, false), has_out_tr(num_rels, false);
    std::vector<std::optional<size_t>> true_q_vidx(num_rels);
    for (size_t i = 0; i < vclauses.size(); ++i) {
        const VirtualClause& vc = vclauses[i];
        if (!vc.body.has_value() && vc.head.has_value()) {
            has_fact[vc.head->rel_id] = true;
        } else if (vc.body.has_value() && vc.head.has_value()) {
            has_out_tr[vc.body->rel_id] = true;
        } else if (vc.body.has_value() && !vc.head.has_value()) {
            Term* q = vc.constraint ? simplify_chc_term(th, vc.constraint) : th.true_term();
            if (q == th.true_term() && !true_q_vidx[vc.body->rel_id].has_value()) {
                true_q_vidx[vc.body->rel_id] = i;
            }
        }
    }
    for (uint32_t r = 0; r < num_rels; ++r) {
        if (live[r] && prob.rels[r].arity() == 0 && !has_fact[r] && !has_out_tr[r] &&
            true_q_vidx[r].has_value()) {
            out.peeled_sink_rels.insert(r);
            live[r] = false;
        }
    }
    if (!out.peeled_sink_rels.empty()) {
        std::vector<VirtualClause> peeled;
        peeled.reserve(vclauses.size());
        for (size_t i = 0; i < vclauses.size(); ++i) {
            const VirtualClause& vc = vclauses[i];
            if (vc.body.has_value() && out.peeled_sink_rels.count(vc.body->rel_id)) continue;
            if (vc.head.has_value() && out.peeled_sink_rels.count(vc.head->rel_id)) {
                VirtualClause qv = vc;
                qv.head.reset();
                const auto& qorigs = vclauses[*true_q_vidx[vc.head->rel_id]].origins;
                qv.origins.insert(qv.origins.end(), qorigs.begin(), qorigs.end());
                peeled.push_back(std::move(qv));
            } else {
                peeled.push_back(vc);
            }
        }
        vclauses = std::move(peeled);
    }

    // 6. Linear Chain Inlining: collapse `P(x) /\ phi => Q(y)` when Q is non-self-looping
    //    and has single incoming or single outgoing edge (shrinks CFGs to loop heads!)
    if (inline_chains) {
        uint32_t cur_live = 0;
        for (uint32_t r = 0; r < num_rels; ++r) {
            if (live[r]) ++cur_live;
        }
        bool did_inline = true;
        uint32_t inline_rounds = 0;
        while (did_inline && cur_live > 1 && inline_rounds < 512 && !is_timed_out(timeout)) {
            did_inline = false;
            ++inline_rounds;

            std::vector<std::vector<size_t>> in_idx(num_rels), out_idx(num_rels);
            std::vector<bool> has_self(num_rels, false);
            for (size_t ci = 0; ci < vclauses.size(); ++ci) {
                const VirtualClause& vc = vclauses[ci];
                if (vc.body.has_value() && vc.head.has_value() &&
                    vc.body->rel_id == vc.head->rel_id) {
                    has_self[vc.body->rel_id] = true;
                }
                if (vc.head.has_value()) in_idx[vc.head->rel_id].push_back(ci);
                if (vc.body.has_value()) out_idx[vc.body->rel_id].push_back(ci);
            }

            // Prefer true 1-in-1-out nodes first, then 1-in-k-out / k-in-1-out (product <= 4)
            std::optional<uint32_t> pick;
            size_t best_cost = 999999;
            for (uint32_t r = 0; r < num_rels; ++r) {
                if (!live[r] || has_self[r]) continue;
                size_t nin = in_idx[r].size();
                size_t nout = out_idx[r].size();
                if (nin == 0 || nout == 0) continue;
                if (!((nin == 1 && nout <= 4) || (nout == 1 && nin <= 4))) continue;
                size_t prod = nin * nout;
                if (vclauses.size() - nin - nout + prod > 256) continue;

                // Estimate DAG size of composed clauses
                size_t max_in_dag = 0, max_out_dag = 0;
                for (size_t ii : in_idx[r])
                    max_in_dag = std::max(max_in_dag, dag_size(vclauses[ii].constraint));
                for (size_t oi : out_idx[r])
                    max_out_dag = std::max(max_out_dag, dag_size(vclauses[oi].constraint));
                if (max_in_dag + max_out_dag > 2048) continue;

                // For BV, require exact QF WP or SP reconstructibility before inlining!
                if (out.pure_bv || prob.has_bv()) {
                    const RelSym& qr = prob.rels[r];
                    std::unordered_set<TermVariable*> qset(qr.canonical_params.begin(),
                                                           qr.canonical_params.end());
                    bool exact_out = true;
                    for (size_t oi : out_idx[r]) {
                        VirtualClause oc = clone_virtual_fresh(th, vclauses[oi], "bchk");
                        std::vector<Term*> ps;
                        if (oc.constraint && oc.constraint != th.true_term())
                            ps.push_back(oc.constraint);
                        for (size_t j = 0; j < qr.arity() && j < oc.body->args.size(); ++j)
                            ps.push_back(th.mk_eq(qr.canonical_params[j], oc.body->args[j]));
                        std::unordered_set<TermVariable*> keep_out = qset;
                        if (oc.head.has_value()) {
                            for (Term* a : oc.head->args)
                                for (TermVariable* fv : a->free_vars()) keep_out.insert(fv);
                        }
                        bool ex = false;
                        (void)eq_elim_non_keep(th, mk_conj(th, ps), keep_out, ex, timeout);
                        if (!ex) {
                            exact_out = false;
                            break;
                        }
                    }
                    bool exact_in = true;
                    if (!exact_out) {
                        for (size_t ii : in_idx[r]) {
                            VirtualClause ic = clone_virtual_fresh(th, vclauses[ii], "bchki");
                            std::vector<Term*> ps;
                            if (ic.constraint && ic.constraint != th.true_term())
                                ps.push_back(ic.constraint);
                            for (size_t j = 0; j < qr.arity() && j < ic.head->args.size(); ++j)
                                ps.push_back(th.mk_eq(qr.canonical_params[j], ic.head->args[j]));
                            bool ex = false;
                            (void)eq_elim_non_keep(th, mk_conj(th, ps), qset, ex, timeout);
                            if (!ex) {
                                exact_in = false;
                                break;
                            }
                        }
                    }
                    if (!exact_out && !exact_in) continue;
                }

                size_t cost = prod * 1000 + max_in_dag + max_out_dag;
                if (cost < best_cost) {
                    best_cost = cost;
                    pick = r;
                }
            }

            if (!pick.has_value()) break;
            uint32_t q = *pick;

            LinearInlineRec rec;
            rec.rel_id = q;
            std::unordered_set<size_t> removed_idx;
            for (size_t ii : in_idx[q]) {
                rec.in_clauses.push_back(vclauses[ii]);
                removed_idx.insert(ii);
            }
            for (size_t oi : out_idx[q]) {
                rec.out_clauses.push_back(vclauses[oi]);
                removed_idx.insert(oi);
            }

            std::vector<VirtualClause> next_vclauses;
            next_vclauses.reserve(vclauses.size() + rec.in_clauses.size() * rec.out_clauses.size());
            for (size_t ci = 0; ci < vclauses.size(); ++ci) {
                if (!removed_idx.count(ci)) next_vclauses.push_back(std::move(vclauses[ci]));
            }

            bool composed_unsat_direct = false;
            ChcCounterexample direct_cex;
            bool composed_unknown_nullary = false;
            for (const VirtualClause& ic : rec.in_clauses) {
                for (const VirtualClause& oc : rec.out_clauses) {
                    VirtualClause comp = compose_linear_clauses(th, ic, oc, timeout);
                    if (comp.constraint == th.false_term()) continue;
                    if (!comp.body.has_value() && !comp.head.has_value()) {
                        // Composed fact -> query (0-step direct path!)
                        ChcWorkerSolver qw(th, out.worker_mode(), 0, timeout, sat_solver);
                        qw.assert_formula(comp.constraint);
                        LBool qr = qw.check_sat();
                        if (qr == LBool::SAT) {
                            if (auto cex = resolve_origin_chain_cex(
                                    prob, out.worker_mode(), comp.origins, timeout, sat_solver)) {
                                composed_unsat_direct = true;
                                direct_cex = std::move(*cex);
                                break;
                            }
                        } else if (qr != LBool::UNSAT) {
                            composed_unknown_nullary = true;
                        }
                        continue;
                    }
                    next_vclauses.push_back(std::move(comp));
                }
                if (composed_unsat_direct) break;
            }
            if (composed_unsat_direct) {
                out.trivial_unsat = true;
                out.trivial_cex = std::move(direct_cex);
                return true;
            }
            if (composed_unknown_nullary) {
                out.reject_reason = "unknown-composed-query";
                return false;
            }

            live[q] = false;
            --cur_live;
            out.linear_inlined_rels.insert(q);
            out.linear_inline_stack.push_back(std::move(rec));
            vclauses = std::move(next_vclauses);
            did_inline = true;
        }
    }

    // Collect final active relations
    for (uint32_t r = 0; r < num_rels; ++r) {
        if (live[r]) {
            out.rel_to_active_idx[r] = static_cast<uint32_t>(out.active_rels.size());
            out.active_rels.push_back(r);
        }
    }
    if (out.active_rels.empty()) {
        // All relations were inlined and all fact->query compositions were UNSAT!
        auto sol = out.build_solution(th.true_term(), timeout, sat_solver);
        if (sol.has_value()) {
            out.trivial_sat = true;
            out.trivial_solution = std::move(*sol);
            return true;
        }
        out.reject_reason = "no-active-relations";
        return false;
    }
    if (out.active_rels.size() > kMaxActiveRels) {
        out.reject_reason = "too-many-relations";
        return false;
    }

    // 7. Allocate canonical state variables `x` and `xp` with compact location encoding!
    if (out.active_rels.size() == 1) {
        out.loc_enc = LocEncoding::None;
        out.loc_var_count = 0;
        const RelSym& rs = prob.rels[out.active_rels[0]];
        out.active_param_slot.resize(1);
        out.active_param_slot[0].resize(rs.arity());
        for (size_t j = 0; j < rs.arity(); ++j) {
            Sort* ps = rs.canonical_params[j]->sort();
            TermVariable* xv = th.create_fresh_term_variable("ts_x_" + std::to_string(j), ps);
            TermVariable* xpv = th.create_fresh_term_variable("ts_xp_" + std::to_string(j), ps);
            out.active_param_slot[0][j] = static_cast<uint32_t>(j);
            out.x.push_back(xv);
            out.xp.push_back(xpv);
            out.x_set.insert(xv);
            out.xp_set.insert(xpv);
        }
    } else {
        uint32_t m = static_cast<uint32_t>(out.active_rels.size());
        if (!prob.has_bv() && prob.has_ints()) {
            out.loc_enc = LocEncoding::IntLoc;
            out.loc_var_count = 1;
            TermVariable* lv = th.create_fresh_term_variable("loc", th.int_sort());
            TermVariable* lpv = th.create_fresh_term_variable("locp", th.int_sort());
            out.x.push_back(lv);
            out.xp.push_back(lpv);
            out.x_set.insert(lv);
            out.xp_set.insert(lpv);
        } else if (!prob.has_bv() && prob.has_reals()) {
            out.loc_enc = LocEncoding::RealLoc;
            out.loc_var_count = 1;
            TermVariable* lv = th.create_fresh_term_variable("loc", th.real_sort());
            TermVariable* lpv = th.create_fresh_term_variable("locp", th.real_sort());
            out.x.push_back(lv);
            out.xp.push_back(lpv);
            out.x_set.insert(lv);
            out.xp_set.insert(lpv);
        } else {
            out.loc_enc = LocEncoding::BoolBits;
            out.loc_var_count = 1;
            while ((1u << out.loc_var_count) < m) ++out.loc_var_count;
            for (uint32_t b = 0; b < out.loc_var_count; ++b) {
                TermVariable* lv = th.create_fresh_term_variable(
                    "loc_" + std::to_string(b), th.bool_sort());
                TermVariable* lpv = th.create_fresh_term_variable(
                    "locp_" + std::to_string(b), th.bool_sort());
                out.x.push_back(lv);
                out.xp.push_back(lpv);
                out.x_set.insert(lv);
                out.xp_set.insert(lpv);
            }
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

    auto emit_unused_defaults = [&](uint32_t aidx, const std::vector<TermVariable*>& st,
                                    std::vector<Term*>& parts) {
        if (!out.use_loc()) return;
        std::vector<bool> used(st.size(), false);
        for (uint32_t s : out.active_param_slot[aidx]) used[s] = true;
        for (size_t s = out.loc_var_count; s < st.size(); ++s) {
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

    std::unordered_set<TermVariable*> keep_xxp = out.x_set;
    keep_xxp.insert(out.xp_set.begin(), out.xp_set.end());

    // 8. Encode virtual clauses into FactEntry / TransEntry / BadEntry
    for (const VirtualClause& vc : vclauses) {
        if (is_timed_out(timeout)) {
            out.reject_reason = "timeout";
            return false;
        }
        if (!vc.body.has_value() && vc.head.has_value()) {
            auto it = out.rel_to_active_idx.find(vc.head->rel_id);
            if (it == out.rel_to_active_idx.end()) continue;
            const uint32_t aidx = it->second;

            std::unordered_map<TermVariable*, Term*> subst;
            std::vector<std::pair<Term*, Term*>> deferred_eqs;
            for (size_t j = 0; j < vc.head->args.size(); ++j) {
                Term* arg = vc.head->args[j];
                TermVariable* sx = out.x[out.active_param_slot[aidx][j]];
                if (arg->is_variable() && !subst.count(arg->as_var())) {
                    subst[arg->as_var()] = sx;
                } else {
                    deferred_eqs.emplace_back(sx, arg);
                }
            }
            std::vector<Term*> parts;
            if (out.use_loc()) {
                parts.push_back(out.loc_eq_formula(aidx, out.x));
                emit_unused_defaults(aidx, out.x, parts);
            }
            if (vc.constraint && vc.constraint != th.true_term()) {
                parts.push_back(substitute_term(th, vc.constraint, subst));
            }
            for (const auto& [lhs, rhs] : deferred_eqs) {
                parts.push_back(th.mk_eq(lhs, substitute_term(th, rhs, subst)));
            }
            Term* f = normalize_arith_terms(th, simplify_chc_term(th, mk_conj(th, parts)), timeout);
            if (f == th.false_term()) continue;
            bool exact = false;
            Term* elim = eq_elim_non_keep(th, f, out.x_set, exact, timeout);
            FactEntry fe;
            fe.origins = vc.origins;
            fe.formula = elim;
            fe.local_vars = collect_locals(fe.formula, out.x_set, nullptr);
            out.facts.push_back(std::move(fe));
        } else if (vc.body.has_value() && vc.head.has_value()) {
            auto it1 = out.rel_to_active_idx.find(vc.body->rel_id);
            auto it2 = out.rel_to_active_idx.find(vc.head->rel_id);
            if (it1 == out.rel_to_active_idx.end() || it2 == out.rel_to_active_idx.end()) continue;
            const uint32_t a1 = it1->second;
            const uint32_t a2 = it2->second;

            std::unordered_map<TermVariable*, Term*> subst;
            std::vector<std::pair<Term*, Term*>> deferred_eqs;
            for (size_t j = 0; j < vc.body->args.size(); ++j) {
                Term* arg = vc.body->args[j];
                TermVariable* sx = out.x[out.active_param_slot[a1][j]];
                if (arg->is_variable() && !subst.count(arg->as_var())) {
                    subst[arg->as_var()] = sx;
                } else {
                    deferred_eqs.emplace_back(sx, arg);
                }
            }
            for (size_t j = 0; j < vc.head->args.size(); ++j) {
                Term* arg = vc.head->args[j];
                TermVariable* sxp = out.xp[out.active_param_slot[a2][j]];
                if (arg->is_variable() && !subst.count(arg->as_var())) {
                    subst[arg->as_var()] = sxp;
                } else {
                    deferred_eqs.emplace_back(sxp, arg);
                }
            }
            std::vector<Term*> parts;
            if (out.use_loc()) {
                parts.push_back(out.loc_eq_formula(a1, out.x));
                emit_unused_defaults(a1, out.x, parts);
                parts.push_back(out.loc_eq_formula(a2, out.xp));
                emit_unused_defaults(a2, out.xp, parts);
            }
            if (vc.constraint && vc.constraint != th.true_term()) {
                parts.push_back(substitute_term(th, vc.constraint, subst));
            }
            for (const auto& [lhs, rhs] : deferred_eqs) {
                parts.push_back(th.mk_eq(lhs, substitute_term(th, rhs, subst)));
            }
            Term* raw_conj = mk_conj(th, parts);
            Term* f = (dag_size(raw_conj) > 4000)
                          ? normalize_arith_terms(th, raw_conj, timeout)
                          : normalize_arith_terms(th, simplify_chc_term(th, raw_conj), timeout);
            if (f == th.false_term()) continue;
            bool exact = false;
            Term* elim = eq_elim_non_keep(th, f, keep_xxp, exact, timeout);

            TransEntry te;
            te.origins = vc.origins;
            te.formula = elim;
            te.local_vars = collect_locals(te.formula, out.x_set, &out.xp_set);
            out.trans.push_back(std::move(te));
        } else if (vc.body.has_value() && !vc.head.has_value()) {
            auto it = out.rel_to_active_idx.find(vc.body->rel_id);
            if (it == out.rel_to_active_idx.end()) continue;
            const uint32_t aidx = it->second;

            std::unordered_map<TermVariable*, Term*> subst;
            std::vector<std::pair<Term*, Term*>> deferred_eqs;
            for (size_t j = 0; j < vc.body->args.size(); ++j) {
                Term* arg = vc.body->args[j];
                TermVariable* sx = out.x[out.active_param_slot[aidx][j]];
                if (arg->is_variable() && !subst.count(arg->as_var())) {
                    subst[arg->as_var()] = sx;
                } else {
                    deferred_eqs.emplace_back(sx, arg);
                }
            }
            std::vector<Term*> parts;
            if (out.use_loc()) {
                parts.push_back(out.loc_eq_formula(aidx, out.x));
                emit_unused_defaults(aidx, out.x, parts);
            }
            if (vc.constraint && vc.constraint != th.true_term()) {
                parts.push_back(substitute_term(th, vc.constraint, subst));
            }
            for (const auto& [lhs, rhs] : deferred_eqs) {
                parts.push_back(th.mk_eq(lhs, substitute_term(th, rhs, subst)));
            }
            Term* f = normalize_arith_terms(th, simplify_chc_term(th, mk_conj(th, parts)), timeout);
            if (f == th.false_term()) continue;

            BadEntry be;
            be.origins = vc.origins;
            bool exact = false;
            Term* elim = eq_elim_non_keep(th, f, out.x_set, exact, timeout);
            be.formula = elim;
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
        auto sol = out.build_solution(th.false_term(), timeout, sat_solver);
        if (sol.has_value()) {
            out.trivial_sat = true;
            out.trivial_solution = std::move(*sol);
            return true;
        }
        out.reject_reason = "empty-facts-reconstruct-failed";
        return false;
    }
    if (out.bads.empty()) {
        auto sol = out.build_solution(th.true_term(), timeout, sat_solver);
        if (sol.has_value()) {
            out.trivial_sat = true;
            out.trivial_solution = std::move(*sol);
            return true;
        }
        out.reject_reason = "empty-bads-reconstruct-failed";
        return false;
    }

    return true;
}


// =========================================================================
// Houdini 1-Inductive Auxiliary Invariant Discovery (Guarded & Fast)
// =========================================================================

AuxInvResult discover_aux_invariants(const LinearTS& ts,
                                     bool use_karr,
                                     bool use_interval,
                                     const TimeoutHandler* timeout,
                                     const std::string& sat_solver) {
    AuxInvResult res;
    Theory& th = *ts.th;
    res.conjunction = th.true_term();
    const ChcProblem& prob = *ts.prob;

    // Seed location domain invariant (`0 <= loc <= m-1`) when using Int/Real location encoding
    if (ts.loc_enc == LocEncoding::IntLoc || ts.loc_enc == LocEncoding::RealLoc) {
        Term* dom = ts.loc_domain_formula(ts.x);
        if (dom && dom != th.true_term()) {
            res.invariants.push_back(dom);
            res.conjunction = dom;
        }
    }

    if (is_timed_out(timeout)) return res;

    // On truly massive transition systems (very high arity or giant DAG), keep aux mining
    // lightweight so we don't burn the solver budget before Split-TPA / k-Induction starts!
    size_t total_tr_dag = 0;
    for (const TransEntry& te : ts.trans) total_tr_dag += dag_size(te.formula);
    const bool huge_ts = (ts.x.size() > 256 || total_tr_dag > 18000);

    std::vector<Term*> candidates;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen;
    auto add_cand = [&](Term* t) {
        if (!t || candidates.size() >= (huge_ts ? 48u : 160u)) return;
        t = simplify_chc_term(th, t);
        if (t == th.true_term() || t == th.false_term()) return;
        if (!is_pure_over_vars(t, ts.x_set)) return;
        if (dag_size(t) > 64) return;
        if (seen.insert(t).second) candidates.push_back(t);
    };

    int64_t karr_ms = compute_slice_ms(timeout, 90, 25, 8);
    int64_t houdini_ms = compute_slice_ms(timeout, huge_ts ? 100 : 220, 45, 5);

    std::vector<Term*> karr_cands;
    if (use_karr && !huge_ts && ts.x.size() <= 120 && total_tr_dag <= 12000 &&
        (prob.has_ints() || prob.has_reals()) && !prob.has_bv() && prob.rels.size() <= 128 &&
        ts.inlined_helpers.empty() && !is_timed_out(timeout)) {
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

    if (use_interval && !huge_ts && ts.x.size() <= 64 && total_tr_dag <= 3500 &&
        prob.clauses.size() <= 64 && (prob.has_ints() || prob.has_reals()) &&
        !prob.has_bv() && prob.rels.size() <= 64 && ts.inlined_helpers.empty() &&
        !is_timed_out(timeout)) {
        PredStore store(prob);
        IntervalPropagator::mine_predicates(prob, store, /*run_karr=*/false);
        for (uint32_t rid : ts.active_rels) {
            for (Term* p : store.preds(rid)) {
                if (Term* lifted = ts.lift_rel_pred(rid, p)) add_cand(lifted);
            }
        }
    }

    // Direct Init conjuncts + numeric directional relaxations + negated Bad_qf conjuncts
    if (ts.facts.size() == 1) {
        std::vector<Term*> iconjs;
        flatten_conjunction(ts.facts[0].formula, iconjs);
        for (Term* c : iconjs) {
            if (!is_pure_over_vars(c, ts.x_set)) continue;
            add_cand(c);
            if (!huge_ts && c->is_application() &&
                c->as_app()->function()->name() == smtlib::EQUALS &&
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
    if (!ts.use_loc()) {
        for (const BadEntry& be : ts.bads) {
            if (!be.qf_formula) continue;
            std::vector<Term*> bconjs;
            flatten_conjunction(be.qf_formula, bconjs);
            if (bconjs.size() <= 6) {
                for (Term* bc : bconjs) add_cand(th.mk_not(bc));
            }
        }
    }

    if (candidates.empty() || is_timed_out(timeout)) return res;

    ScopedSliceTimeout houdini_tmo(timeout, houdini_ms);
    std::vector<bool> alive(candidates.size(), true);
    size_t alive_count = candidates.size();

    // 4a. Batch initiation filter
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
                    for (size_t i = 0; i < candidates.size() && !is_timed_out(&houdini_tmo); ++i) {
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
        if (!init_ok || is_timed_out(&houdini_tmo)) alive_count = 0;
    }

    if (alive_count == 0 || is_timed_out(&houdini_tmo)) return res;

    // 4b. Batch consecution fixedpoint filter
    std::vector<Term*> primed_cands(candidates.size(), nullptr);
    for (size_t i = 0; i < candidates.size(); ++i) {
        if (alive[i]) primed_cands[i] = rename_state_vars(th, candidates[i], ts.x, ts.xp);
    }

    ChcWorkerSolver step_w(th, ts.worker_mode(), 0, &houdini_tmo, sat_solver);
    if (res.conjunction != th.true_term()) step_w.assert_formula(res.conjunction);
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
                for (size_t i = 0; i < candidates.size() && !is_timed_out(&houdini_tmo); ++i) {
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
        if (!karr_cands.empty() && !is_timed_out(timeout)) {
            Term* kc = simplify_chc_term(th, mk_conj(th, karr_cands));
            ScopedSliceTimeout ktmo(timeout, 50);
            ChcWorkerSolver wi(th, ts.worker_mode(), 0, &ktmo, sat_solver);
            wi.assert_formula(ts.instantiate_init(ts.x, nullptr, "hk_i"));
            wi.assert_formula(th.mk_not(kc));
            if (wi.check_sat() == LBool::UNSAT &&
                check_ts_consecution(ts, kc, nullptr, nullptr, &ktmo, sat_solver)) {
                for (Term* k : karr_cands) res.invariants.push_back(k);
                res.conjunction = simplify_chc_term(th, mk_conj(th, res.invariants));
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
// 1-Inductive Invariant Verification & Model Helpers on LinearTS
// =========================================================================

bool check_ts_1inductive(const LinearTS& ts,
                         Term* inv,
                         const TimeoutHandler* timeout,
                         const std::string& sat_solver) {
    if (!inv) return false;
    Theory& th = *ts.th;
    if (!is_pure_over_vars(inv, ts.x_set)) return false;

    ChcWorkerSolver w(th, ts.worker_mode(), 0, timeout, sat_solver);
    // 1. Init(x) /\ !inv(x) UNSAT
    w.push(1);
    w.assert_formula(ts.instantiate_init(ts.x, nullptr, "chk_i"));
    w.assert_formula(th.mk_not(inv));
    LBool r1 = w.check_sat();
    w.pop(1);
    if (r1 != LBool::UNSAT) return false;

    // 2. inv(x) /\ Bad(x) UNSAT
    w.push(1);
    w.assert_formula(inv);
    w.assert_formula(ts.instantiate_bad(ts.x, nullptr, "chk_b"));
    LBool r2 = w.check_sat();
    w.pop(1);
    if (r2 != LBool::UNSAT) return false;

    // 3. inv(x) /\ T(x, x') /\ !inv(x') UNSAT
    if (!ts.trans.empty()) {
        w.assert_formula(inv);
        w.assert_formula(ts.instantiate_trans(ts.x, ts.xp, nullptr, "chk_t"));
        w.assert_formula(th.mk_not(rename_state_vars(th, inv, ts.x, ts.xp)));
        if (w.check_sat() != LBool::UNSAT) return false;
    }
    return true;
}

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

// Extract a pure conjunctive, `or`-free, `ite`-free prime implicant of `formulas` along the
// active SAT model `eval_fn`:
//   - Collapses `(or ...)`, `(implies ...)`, Boolean `(ite ...)`, Boolean `(= ...)` to active branch
//   - Resolves term-level `(ite c t e)` to `t` (+ implicant of `c`) or `e` (+ implicant of `!c`)
// Guarantees O(active-branch size) work even on giant multi-phase / concurrent transition relations!

namespace {

bool extract_model_implicant(Theory& th,
                             const mbp::EvalFn& eval_fn,
                             const std::vector<Term*>& formulas,
                             std::vector<Term*>& out_lits,
                             size_t max_lits = 256) {
    out_lits.clear();
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_pos, seen_neg, lit_set;
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> term_memo;
    std::vector<std::pair<Term*, bool>> work;
    work.reserve(formulas.size() + 32);
    for (Term* f : formulas) {
        if (f && f != th.true_term()) work.emplace_back(f, true);
    }

    // Resolve all term-level `(ite c t e)` inside a term along `eval_fn`, pushing guard obligations
    // onto `work`!
    std::function<Term*(Term*)> resolve_term_ites = [&](Term* t) -> Term* {
        if (!t || t->is_constant() || t->is_variable()) return t;
        if (auto it = term_memo.find(t); it != term_memo.end()) return it->second;
        Term* res = t;
        if (t->is_application()) {
            auto* app = t->as_app();
            std::string_view fn = app->function()->name();
            if (fn == smtlib::ITE && app->num_params() == 3) {
                Term* cond = app->param(0);
                Term* cv = eval_fn(cond);
                if (cv == th.true_term()) {
                    work.emplace_back(cond, true);
                    res = resolve_term_ites(app->param(1));
                } else if (cv == th.false_term()) {
                    work.emplace_back(cond, false);
                    res = resolve_term_ites(app->param(2));
                } else {
                    res = nullptr;
                }
            } else {
                std::vector<Term*> args;
                args.reserve(app->num_params());
                bool changed = false;
                for (Term* p : app->parameters()) {
                    Term* np = resolve_term_ites(p);
                    if (!np) {
                        res = nullptr;
                        break;
                    }
                    if (np != p) changed = true;
                    args.push_back(np);
                }
                if (res && changed) res = th.term(app->function(), args);
            }
        } else if (t->is_annotated()) {
            res = resolve_term_ites(t->as_annot()->subterm());
        } else if (t->is_let()) {
            res = nullptr;
        }
        term_memo[t] = res;
        return res;
    };

    size_t steps = 0;
    while (!work.empty()) {
        if (++steps > 4096 || out_lits.size() > max_lits) return false;
        auto [t, pos] = work.back();
        work.pop_back();
        if (!t) continue;
        if (t->is_annotated()) {
            work.emplace_back(t->as_annot()->subterm(), pos);
            continue;
        }
        if (t == th.true_term()) {
            if (!pos) return false;
            continue;
        }
        if (t == th.false_term()) {
            if (pos) return false;
            continue;
        }
        auto& vis = pos ? seen_pos : seen_neg;
        if (!vis.insert(t).second) continue;

        if (t->is_variable()) {
            Term* lit = pos ? t : th.mk_not(t);
            if (lit_set.insert(lit).second) out_lits.push_back(lit);
            continue;
        }
        if (!t->is_application()) return false;

        auto* app = t->as_app();
        std::string_view fn = app->function()->name();
        if (fn == smtlib::NOT && app->num_params() == 1) {
            work.emplace_back(app->param(0), !pos);
            continue;
        }
        if (fn == smtlib::AND) {
            if (pos) {
                for (Term* p : app->parameters()) work.emplace_back(p, true);
            } else {
                bool picked = false;
                for (Term* p : app->parameters()) {
                    if (eval_fn(p) == th.false_term()) {
                        work.emplace_back(p, false);
                        picked = true;
                        break;
                    }
                }
                if (!picked) return false;
            }
            continue;
        }
        if (fn == smtlib::OR) {
            if (!pos) {
                for (Term* p : app->parameters()) work.emplace_back(p, false);
            } else {
                bool picked = false;
                for (Term* p : app->parameters()) {
                    if (eval_fn(p) == th.true_term()) {
                        work.emplace_back(p, true);
                        picked = true;
                        break;
                    }
                }
                if (!picked) return false;
            }
            continue;
        }
        if (fn == smtlib::IMPLIES && app->num_params() == 2) {
            Term* a = app->param(0);
            Term* b = app->param(1);
            if (!pos) {
                work.emplace_back(a, true);
                work.emplace_back(b, false);
            } else {
                if (eval_fn(a) == th.false_term()) work.emplace_back(a, false);
                else if (eval_fn(b) == th.true_term()) work.emplace_back(b, true);
                else return false;
            }
            continue;
        }
        if (fn == smtlib::XOR && app->num_params() == 2) {
            Term* a = app->param(0);
            Term* b = app->param(1);
            Term* av = eval_fn(a);
            if (av == th.true_term()) {
                work.emplace_back(a, true);
                work.emplace_back(b, !pos);
            } else if (av == th.false_term()) {
                work.emplace_back(a, false);
                work.emplace_back(b, pos);
            } else {
                return false;
            }
            continue;
        }
        if (fn == smtlib::ITE && app->num_params() == 3 && t->sort()->real_sort()->is_bool_sort()) {
            Term* cond = app->param(0);
            Term* cv = eval_fn(cond);
            if (cv == th.true_term()) {
                work.emplace_back(cond, true);
                work.emplace_back(app->param(1), pos);
            } else if (cv == th.false_term()) {
                work.emplace_back(cond, false);
                work.emplace_back(app->param(2), pos);
            } else {
                return false;
            }
            continue;
        }
        if (fn == smtlib::EQUALS && app->num_params() == 2 &&
            app->param(0)->sort()->real_sort()->is_bool_sort()) {
            Term* a = app->param(0);
            Term* b = app->param(1);
            Term* av = eval_fn(a);
            if (av == th.true_term()) {
                work.emplace_back(a, true);
                work.emplace_back(b, pos);
            } else if (av == th.false_term()) {
                work.emplace_back(a, false);
                work.emplace_back(b, !pos);
            } else {
                return false;
            }
            continue;
        }

        // Atomic theory predicate (resolve any nested term-level ITEs along the model!)
        Term* resolved = resolve_term_ites(t);
        if (!resolved) return false;
        Term* lit = pos ? resolved : th.mk_not(resolved);
        if (lit_set.insert(lit).second) out_lits.push_back(lit);
    }
    return !out_lits.empty() && out_lits.size() <= max_lits;
}

// Project a SAT model of `formulas` onto `keep_vars` via:
//   1) `extract_model_implicant` (collapses ALL `or`/`implies`/`ite` to 1 linear conjunctive path!)
//   2) `eq_elim_non_keep` (eliminates 90%+ primed/local equalities in O(N) time!)
//   3) Guarded `mbp::generalize_model` ONLY when <= 16 elim vars remain (zero FM blowup/hang!)

} // namespace

Term* project_implicant_mbp(Theory& th,
                            const mbp::EvalFn& eval_fn,
                            const std::vector<Term*>& formulas,
                            const std::vector<TermVariable*>& keep_vars,
                            const std::vector<TermVariable*>& canon_vars,
                            size_t max_out_dag,
                            bool allow_bv) {
    if (formulas.empty()) return nullptr;
    for (Term* f : formulas) {
        if (f && term_contains_quantifier(f)) return nullptr;
    }

    std::vector<Term*> imp_lits;
    if (!extract_model_implicant(th, eval_fn, formulas, imp_lits, 200)) return nullptr;

    std::unordered_set<TermVariable*> keep_set(keep_vars.begin(), keep_vars.end());
    Term* imp_conj = mk_conj(th, imp_lits);
    bool exact = false;
    Term* reduced = eq_elim_non_keep(th, imp_conj, keep_set, exact);
    if (!reduced || reduced == th.false_term()) return nullptr;
    if (reduced == th.true_term()) return nullptr;

    if (exact) {
        Term* simp = simplify_chc_term(th, reduced);
        if (simp && simp != th.true_term() && simp != th.false_term() &&
            is_pure_over_vars(simp, keep_set) && dag_size(simp) <= max_out_dag) {
            return rename_state_vars(th, simp, keep_vars, canon_vars);
        }
        return nullptr;
    }

    // Collect remaining variables to eliminate via MBP (strictly capped to avoid FM blowup!)
    std::vector<Term*> red_lits;
    flatten_conjunction(reduced, red_lits);
    if (red_lits.empty() || red_lits.size() > 160) return nullptr;

    std::vector<Term*> elim_terms;
    std::unordered_set<TermVariable*> seen_elim;
    for (Term* l : red_lits) {
        for (TermVariable* fv : l->free_vars()) {
            if (keep_set.count(fv)) continue;
            Sort* rs = fv->sort()->real_sort();
            if (!rs->is_int_sort() && !rs->is_real_sort() && !rs->is_bool_sort() &&
                !(allow_bv && rs->is_bitvec_sort())) {
                return nullptr;
            }
            if (seen_elim.insert(fv).second) elim_terms.push_back(fv);
        }
    }
    if (elim_terms.empty()) {
        Term* simp = simplify_chc_term(th, reduced);
        if (simp && simp != th.true_term() && simp != th.false_term() &&
            is_pure_over_vars(simp, keep_set) && dag_size(simp) <= max_out_dag) {
            return rename_state_vars(th, simp, keep_vars, canon_vars);
        }
        return nullptr;
    }
    if (elim_terms.size() > 16) return nullptr;

    try {
        Term* proj = mbp::generalize_model(th, eval_fn, red_lits, elim_terms,
                                           mbp::GenMode::PROJ_LOCAL, 8);
        if (proj && proj != th.false_term() && proj != th.true_term() &&
            is_pure_over_vars(proj, keep_set) && dag_size(proj) <= max_out_dag) {
            Term* simp = simplify_chc_term(th, proj);
            if (simp && simp != th.true_term() && simp != th.false_term()) {
                return rename_state_vars(th, simp, keep_vars, canon_vars);
            }
        }
    } catch (const std::exception&) {
    }
    return nullptr;
}

// Extract a generalized cube over canonical `ts.x` from an active SAT model in `w`,
// projecting `formulas_over_state` onto `keep_vars` via implicant+MBP (with point-model fallback).

Term* extract_mbp_state_cube(const LinearTS& ts,
                             ChcWorkerSolver& w,
                             const std::vector<TermVariable*>& keep_vars,
                             const std::vector<Term*>& formulas,
                             bool allow_mbp) {
    Theory& th = *ts.th;

    if (allow_mbp && !formulas.empty()) {
        mbp::EvalFn eval_fn = [&](Term* t) -> Term* { return w.eval(t); };
        if (Term* proj = project_implicant_mbp(th, eval_fn, formulas, keep_vars, ts.x, 512, true)) {
            return proj;
        }
    }

    // Fallback: exact concrete point cube over `keep_vars` renamed to `ts.x`
    std::vector<Term*> eqs;
    eqs.reserve(keep_vars.size());
    for (size_t i = 0; i < keep_vars.size() && i < ts.x.size(); ++i) {
        Term* ev = w.eval(keep_vars[i]);
        if (!ev || !ev->free_vars().empty()) return nullptr;
        eqs.push_back(th.mk_eq(ts.x[i], ev));
    }
    return simplify_chc_term(th, mk_conj(th, eqs));
}

} // namespace helix::chc::tpa_detail
