#include "chc/engines/ts_common/chc_linear_ts_internal.hpp"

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

namespace helix::chc::ts_detail {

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


Term* normalize_arith_terms(Theory& th, Term* root, const TimeoutHandler* timeout) {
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

// Handles `v = rhs`, `rhs = v`, Bool `(not (= v rhs))` -> `v = !rhs`,
// arithmetic offset `(+ v c) = rhs` -> `v = (- rhs c)`, and BV offset `(bvadd v c) = rhs` -> `v = (bvsub rhs c)`.
bool try_solve_atom_for_var(Theory& th,
                            Term* c,
                            const std::function<bool(TermVariable*)>& target_ok,
                            TermVariable*& out_var,
                            Term*& out_rhs,
                            size_t max_rhs_dag) {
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
                       const TimeoutHandler* timeout) {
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


} // namespace helix::chc::ts_detail
