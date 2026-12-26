#include "chc/chc_quant_array.hpp"

#include "chc/chc_verifier.hpp"
#include "convert/smt_affine_term.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"
#include "model/mbp/mbp.hpp"

#include <algorithm>
#include <array>
#include <deque>
#include <functional>
#include <queue>
#include <unordered_map>
#include <unordered_set>

namespace helix::chc {

namespace {

constexpr uint32_t INF_LEVEL = UINT32_MAX;

using TermSet = std::unordered_set<Term*, TermPtrHash, TermPtrEq>;
using TermMap = std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq>;

bool is_clean_ground_val(const Term* t) {
    return t && t->free_vars().empty() && !term_has_leaked_aux_symbol(t);
}

Term* unwrap_store_base(Term* arr) {
    Term* cur = strip_annotations(arr);
    while (cur && cur->is_application() && cur->as_app()->function()->name() == smtlib::STORE &&
           cur->as_app()->num_params() == 3) {
        cur = strip_annotations(cur->as_app()->param(0));
    }
    return cur;
}

struct IndexPool {
    std::vector<Term*> all;
    TermSet seen_all;
    std::unordered_map<Term*, std::vector<Term*>, TermPtrHash, TermPtrEq> by_arr;
    std::vector<std::pair<Term*, Term*>> arr_aliases;

    void add_global(Term* idx) {
        if (!idx) return;
        if (seen_all.insert(idx).second) all.push_back(idx);
    }

    void add_for_arr(Term* arr, Term* idx) {
        if (!idx) return;
        if (seen_all.insert(idx).second) all.push_back(idx);
        if (arr) {
            auto& vec = by_arr[arr];
            if (std::find(vec.begin(), vec.end(), idx) == vec.end()) vec.push_back(idx);
        }
    }

    void add_alias(Term* a, Term* b) {
        if (a && b && a != b) arr_aliases.emplace_back(a, b);
    }

    // Propagate indices across array equalities/store-chains (`(= a1 a2)`, `(= a1 (store a2 ...))`).
    void propagate_aliases() {
        if (arr_aliases.empty()) return;
        bool changed = true;
        for (int pass = 0; pass < 8 && changed; ++pass) {
            changed = false;
            for (const auto& [a, b] : arr_aliases) {
                auto sync_dir = [&](Term* src, Term* dst) {
                    auto it = by_arr.find(src);
                    if (it == by_arr.end() || it->second.empty()) return;
                    auto src_copy = it->second;
                    auto& dst_vec = by_arr[dst];
                    for (Term* idx : src_copy) {
                        if (std::find(dst_vec.begin(), dst_vec.end(), idx) == dst_vec.end()) {
                            dst_vec.push_back(idx);
                            changed = true;
                        }
                    }
                };
                sync_dir(a, b);
                sync_dir(b, a);
            }
        }
    }
};

// Collect all `select` and `store` index terms appearing in `root`, grouped by base array,
// plus array equality/store-chain aliases for precise array-scoped E-matching.
void collect_index_pool(Term* root, IndexPool& pool) {
    if (!root) return;
    TermSet vis;
    std::vector<Term*> stk{root};
    while (!stk.empty()) {
        Term* t = strip_annotations(stk.back());
        stk.pop_back();
        if (!t || !vis.insert(t).second) continue;
        if (t->is_application()) {
            auto* app = t->as_app();
            std::string_view nm = app->function()->name();
            if ((nm == smtlib::SELECT && app->num_params() == 2) ||
                (nm == smtlib::STORE && app->num_params() == 3)) {
                Term* base_arr = unwrap_store_base(app->param(0));
                Term* idx = strip_annotations(app->param(1));
                pool.add_for_arr(base_arr, idx);
            } else if (nm == smtlib::EQUALS && app->num_params() == 2 &&
                       app->param(0)->sort()->real_sort()->is_array_sort()) {
                Term* a0 = strip_annotations(app->param(0));
                Term* a1 = strip_annotations(app->param(1));
                Term* b0 = unwrap_store_base(a0);
                Term* b1 = unwrap_store_base(a1);
                if (b0->is_variable() && b1->is_variable() && b0 != b1) {
                    pool.add_alias(b0, b1);
                }
                auto bind_store_lhs = [&](Term* lhs, Term* rhs) {
                    if (!lhs->is_variable()) return;
                    Term* cur = rhs;
                    while (cur && cur->is_application() &&
                           cur->as_app()->function()->name() == smtlib::STORE &&
                           cur->as_app()->num_params() == 3) {
                        pool.add_for_arr(lhs, strip_annotations(cur->as_app()->param(1)));
                        cur = strip_annotations(cur->as_app()->param(0));
                    }
                };
                bind_store_lhs(a0, a1);
                bind_store_lhs(a1, a0);
            }
            for (Term* p : app->parameters()) stk.push_back(p);
        } else if (t->is_let()) {
            for (Term* v : t->as_let()->values()) stk.push_back(v);
            stk.push_back(t->as_let()->subterm());
        }
    }
}

void sync_clause_array_aliases(const HornClause& c, IndexPool& pool) {
    if (c.head.has_value() && c.body.size() == 1 && c.body[0].rel_id == c.head->rel_id) {
        size_t n = std::min(c.head->args.size(), c.body[0].args.size());
        for (size_t i = 0; i < n; ++i) {
            Term* ha = strip_annotations(c.head->args[i]);
            Term* ba = strip_annotations(c.body[0].args[i]);
            if (ha != ba && ha->sort()->real_sort()->is_array_sort() &&
                ha->is_variable() && ba->is_variable()) {
                pool.add_alias(ha, ba);
            }
        }
    }
    pool.propagate_aliases();
}

void collect_quant_select_idx_pats(Term* body,
                                   TermVariable* qv,
                                   std::vector<std::pair<Term*, Term*>>& out) {
    TermSet vis;
    std::vector<Term*> stk{body};
    while (!stk.empty()) {
        Term* t = strip_annotations(stk.back());
        stk.pop_back();
        if (!t || !vis.insert(t).second) continue;
        if (t->is_quantified()) continue;
        if (t->is_application()) {
            auto* app = t->as_app();
            if (app->function()->name() == smtlib::SELECT && app->num_params() == 2) {
                Term* arr = unwrap_store_base(app->param(0));
                Term* idx = strip_annotations(app->param(1));
                if (idx && term_contains_var(idx, qv)) {
                    bool dup = false;
                    for (const auto& [ea, ei] : out) {
                        if (ea == arr && ei == idx) { dup = true; break; }
                    }
                    if (!dup) out.emplace_back(arr, idx);
                }
            }
            for (Term* p : app->parameters()) stk.push_back(p);
        }
    }
}

void collect_store_keys_from_val(Term* val, std::vector<Term*>& out_keys) {
    Term* cur = strip_annotations(val);
    while (cur && cur->is_application() && cur->as_app()->function()->name() == smtlib::STORE &&
           cur->as_app()->num_params() == 3) {
        out_keys.push_back(strip_annotations(cur->as_app()->param(1)));
        cur = strip_annotations(cur->as_app()->param(0));
    }
}

void collect_select_terms(Term* root, std::vector<ApplicationTerm*>& out) {
    TermSet vis;
    std::vector<Term*> stk{root};
    while (!stk.empty()) {
        Term* t = strip_annotations(stk.back());
        stk.pop_back();
        if (!t || !vis.insert(t).second) continue;
        if (t->is_quantified()) continue;
        if (t->is_application()) {
            auto* app = t->as_app();
            if (app->function()->name() == smtlib::SELECT && app->num_params() == 2) {
                out.push_back(app);
            }
            for (Term* p : app->parameters()) stk.push_back(p);
        }
    }
}

// Negate a lemma cleanly into a conjunction of cube literals.
void negate_lemma_to_cube(Theory& th, Term* lemma, std::vector<Term*>& out_lits) {
    out_lits.clear();
    if (!lemma || lemma == th.true_term()) {
        out_lits.push_back(th.false_term());
        return;
    }
    if (lemma == th.false_term()) return;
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
    if (t->is_application() && t->as_app()->function()->name() == smtlib::IMPLIES &&
        t->as_app()->num_params() == 2) {
        flatten_conjunction(t->as_app()->param(0), out_lits);
        out_lits.push_back(simplify_chc_term(th, th.mk_not(t->as_app()->param(1))));
        return;
    }
    out_lits.push_back(simplify_chc_term(th, th.mk_not(t)));
}

Term* negate_cube_to_lemma(Theory& th, std::span<Term* const> cube_lits) {
    if (cube_lits.empty()) return th.false_term();
    std::vector<Term*> disjs;
    disjs.reserve(cube_lits.size());
    for (Term* l : cube_lits) {
        disjs.push_back(simplify_chc_term(th, th.mk_not(l)));
    }
    return simplify_chc_term(th, mk_disj(th, disjs));
}

Term* subst_rel_params(Theory& th,
                       const std::vector<TermVariable*>& params,
                       std::span<Term* const> args,
                       Term* formula) {
    if (!formula || params.empty() || args.empty()) return formula;
    std::unordered_map<TermVariable*, Term*> sub;
    size_t n = std::min(params.size(), args.size());
    sub.reserve(n * 2 + 1);
    for (size_t i = 0; i < n; ++i) sub[params[i]] = args[i];
    return substitute_term(th, formula, sub);
}

size_t bounded_ast_size(Term* root, size_t limit) {
    if (!root) return 0;
    size_t cnt = 0;
    std::vector<Term*> stk{root};
    while (!stk.empty() && cnt <= limit) {
        Term* t = strip_annotations(stk.back());
        stk.pop_back();
        if (!t) continue;
        ++cnt;
        if (t->is_application()) {
            for (Term* p : t->as_app()->parameters()) stk.push_back(p);
        }
    }
    return cnt;
}

// Soundly simplify a Horn clause constraint ONCE (unletting `(let ...)`, running Boolean unit
// propagation on SeaHorn-style control flags, and exact existential elimination of pure local
// variables defined by top-level `(= v rhs)` while keeping all head/body argument vars intact).
Term* simplify_clause_constraint(Theory& th, const HornClause& c) {
    if (!c.constraint) return th.true_term();
    Term* cur = simplify_chc_term(th, formula_unlet(c.constraint));
    if (!cur || cur == th.true_term() || cur == th.false_term()) return cur;
    if (term_contains_quantifier(cur)) return cur;

    std::unordered_set<TermVariable*> protected_vars;
    auto mark_protected = [&](Term* t) {
        if (!t) return;
        for (TermVariable* fv : t->free_vars()) protected_vars.insert(fv);
    };
    if (c.head.has_value()) {
        for (Term* a : c.head->args) mark_protected(a);
    }
    for (const RelApp& b : c.body) {
        for (Term* a : b.args) mark_protected(a);
    }

    for (int pass = 0; pass < 14; ++pass) {
        std::vector<Term*> conjs;
        flatten_conjunction(cur, conjs);
        if (conjs.empty()) return th.true_term();

        // Phase 1: Boolean unit propagation (keeps protected Bool vars as unit facts!).
        std::unordered_map<TermVariable*, Term*> bsub;
        std::vector<Term*> kept_protected_units;
        for (Term* cj : conjs) {
            Term* s = strip_annotations(cj);
            if (!s) continue;
            if (s == th.false_term()) return th.false_term();
            if (s->is_variable() && s->sort()->is_bool_sort()) {
                TermVariable* v = s->as_var();
                auto it = bsub.find(v);
                if (it != bsub.end()) {
                    if (it->second == th.false_term()) return th.false_term();
                } else {
                    bsub[v] = th.true_term();
                    if (protected_vars.count(v)) kept_protected_units.push_back(v);
                }
            } else if (s->is_application() && s->as_app()->function()->name() == smtlib::NOT &&
                       s->as_app()->num_params() == 1) {
                Term* inner = strip_annotations(s->as_app()->param(0));
                if (inner->is_variable() && inner->sort()->is_bool_sort()) {
                    TermVariable* v = inner->as_var();
                    auto it = bsub.find(v);
                    if (it != bsub.end()) {
                        if (it->second == th.true_term()) return th.false_term();
                    } else {
                        bsub[v] = th.false_term();
                        if (protected_vars.count(v)) kept_protected_units.push_back(th.mk_not(v));
                    }
                }
            } else if (s->is_application() && s->as_app()->function()->name() == smtlib::EQUALS &&
                       s->as_app()->num_params() == 2) {
                Term* a = strip_annotations(s->as_app()->param(0));
                Term* b = strip_annotations(s->as_app()->param(1));
                if (a->is_variable() && (b == th.true_term() || b == th.false_term())) {
                    TermVariable* v = a->as_var();
                    auto it = bsub.find(v);
                    if (it != bsub.end()) {
                        if (it->second != b) return th.false_term();
                    } else {
                        bsub[v] = b;
                        if (protected_vars.count(v)) {
                            kept_protected_units.push_back(b == th.true_term() ? static_cast<Term*>(v) : th.mk_not(v));
                        }
                    }
                } else if (b->is_variable() && (a == th.true_term() || a == th.false_term())) {
                    TermVariable* v = b->as_var();
                    auto it = bsub.find(v);
                    if (it != bsub.end()) {
                        if (it->second != a) return th.false_term();
                    } else {
                        bsub[v] = a;
                        if (protected_vars.count(v)) {
                            kept_protected_units.push_back(a == th.true_term() ? static_cast<Term*>(v) : th.mk_not(v));
                        }
                    }
                }
            }
        }

        if (!bsub.empty()) {
            std::vector<Term*> next_conjs;
            next_conjs.reserve(conjs.size() + kept_protected_units.size());
            for (Term* u : kept_protected_units) next_conjs.push_back(u);
            for (Term* cj : conjs) {
                Term* nc = simplify_chc_term(th, substitute_term(th, cj, bsub));
                if (nc == th.false_term()) return th.false_term();
                if (nc != th.true_term()) next_conjs.push_back(nc);
            }
            Term* next = simplify_chc_term(th, mk_conj(th, next_conjs));
            if (next != cur) {
                cur = next;
                if (cur == th.true_term() || cur == th.false_term()) return cur;
                continue;
            }
        }

        // Phase 2: Exact existential elimination of pure clause-local equalities `(= v rhs)`.
        std::unordered_map<TermVariable*, uint32_t> occ_cnt;
        for (Term* cj : conjs) {
            for (TermVariable* fv : cj->free_vars()) ++occ_cnt[fv];
        }

        std::unordered_map<TermVariable*, Term*> lsub;
        std::unordered_set<TermVariable*> rhs_vars;
        std::unordered_set<size_t> drop_idx;
        for (size_t i = 0; i < conjs.size(); ++i) {
            Term* s = strip_annotations(conjs[i]);
            if (!s || !s->is_application() || s->as_app()->function()->name() != smtlib::EQUALS ||
                s->as_app()->num_params() != 2) {
                continue;
            }
            Term* a = strip_annotations(s->as_app()->param(0));
            Term* b = strip_annotations(s->as_app()->param(1));
            if (!a->sort()->equals_sort(b->sort())) continue;
            auto try_elim = [&](Term* lhs, Term* rhs) -> bool {
                if (!lhs->is_variable()) return false;
                TermVariable* v = lhs->as_var();
                if (protected_vars.count(v) || lsub.count(v) || rhs_vars.count(v)) return false;
                if (term_contains_var(rhs, v) || term_contains_quantifier(rhs)) return false;
                // Avoid cyclic chains inside the same batch
                for (TermVariable* rfv : rhs->free_vars()) {
                    if (lsub.count(rfv)) return false;
                }
                uint32_t other_occ = (occ_cnt[v] > 0) ? (occ_cnt[v] - 1) : 0;
                bool simple_rhs = rhs->is_variable() || rhs->is_constant();
                if (!simple_rhs && !(other_occ <= 2 && bounded_ast_size(rhs, 28) <= 28)) return false;
                lsub[v] = rhs;
                for (TermVariable* rfv : rhs->free_vars()) rhs_vars.insert(rfv);
                drop_idx.insert(i);
                return true;
            };
            if (!try_elim(a, b)) try_elim(b, a);
        }

        if (lsub.empty()) break;
        std::vector<Term*> next_conjs;
        next_conjs.reserve(conjs.size());
        for (size_t i = 0; i < conjs.size(); ++i) {
            if (drop_idx.count(i)) continue;
            Term* nc = simplify_chc_term(th, substitute_term(th, conjs[i], lsub));
            if (nc == th.false_term()) return th.false_term();
            if (nc != th.true_term()) next_conjs.push_back(nc);
        }
        Term* next = simplify_chc_term(th, mk_conj(th, next_conjs));
        if (next == cur) break;
        cur = next;
        if (cur == th.true_term() || cur == th.false_term()) return cur;
    }
    return cur;
}

// =========================================================================
// Syntactic Loop & Array Structure Pre-Analysis (Advisory Candidate Guards)
// =========================================================================

struct RangeGuard {
    // Represents a candidate universal guard over a quantified Int variable `q`,
    // built using a placeholder variable `q_var` (substituted per candidate).
    TermVariable* q_var = nullptr;
    Term* guard = nullptr; // Bool formula over canonical_params + q_var
    Term* base = nullptr;  // Optional base pointer term (nullptr if 0)
    Term* upper = nullptr; // Optional upper counter/bound term
    int64_t stride = 1;
};

struct PairedArrayRelation {
    TermVariable* arr1 = nullptr;
    TermVariable* arr2 = nullptr;
    bool is_reverse = false;
    Term* offset_or_sum = nullptr; // shift: idx2 = idx1 + offset_or_sum; reverse: idx2 = offset_or_sum - idx1
};

struct RelArrayMeta {
    std::vector<uint32_t> arr_params;
    std::vector<uint32_t> int_params;
    std::vector<TermVariable*> written_arrs;                  // Array params modified via `store` in a self-loop
    std::vector<TermVariable*> counters;                      // Loop counters changing in self-loops
    std::vector<std::pair<TermVariable*, int64_t>> counter_steps; // (counter, step) when |step| >= 2
    std::vector<TermVariable*> base_ptrs;                     // Base pointers used in `(+ base counter)`
    std::vector<Term*> bounds;                                // Upper/lower bound terms (param, const, or (div param 2))
    std::vector<int64_t> strides;                             // Strides from `(* s ctr)` or `ctr' = ctr + s`
    std::vector<RangeGuard> range_guards;                     // Candidate range guards for quantified generalization
    std::vector<PairedArrayRelation> paired_arrays;
    // Incoming inter-relation parameter mapping: from predecessor relation clause ->
    // map of (head_param -> body_param_expr), loop-exit bound pairs, and scalar exit conditions.
    struct IncomingMap {
        uint32_t clause_id = 0;
        uint32_t body_rel = 0;
        std::unordered_map<TermVariable*, Term*> head_to_body_arg;
        std::vector<std::pair<TermVariable*, Term*>> exit_bound_pairs; // (body_counter, body_bound_term)
        std::vector<Term*> exit_conds;                                 // Scalar exit conditions over body_rel params
    };
    std::vector<IncomingMap> incoming_maps;
};

// Exact LIA simplification: `(div (c * expr) c) -> expr` for any nonzero constant integer `c`.
Term* simplify_div_mul_cancel(Theory& th, Term* root) {
    if (!root) return root;
    Sort* is = th.int_sort();
    return transform_term(th, root, [&](Term* t) -> Term* {
        if (!t || !t->is_application()) return t;
        auto* app = t->as_app();
        if (app->function()->name() != smtlib::DIV || app->num_params() != 2) return t;
        Term* d = strip_annotations(app->param(1));
        if (!d->is_constant() || !d->as_const()->is_numeral()) return t;
        BigInt c = d->as_const()->as_bigint();
        if (c.is_zero() || c.is_one()) return c.is_one() ? app->param(0) : t;
        BigInt abs_c = c.abs();
        SMTAffineTerm aff = SMTAffineTerm::from_term(app->param(0));
        if (!aff.constant().is_integral() || !BigInt::smt_mod(aff.constant().numerator(), abs_c).is_zero()) {
            return t;
        }
        for (const auto& se : aff.summands()) {
            if (!se.value.is_integral() || !BigInt::smt_mod(se.value.numerator(), abs_c).is_zero()) {
                return t;
            }
        }
        aff.mul(Rational::value_of(BigInt(1), c));
        return simplify_chc_term(th, aff.to_term(th, is));
    });
}

Term* resolve_local_def(Theory& th,
                        Term* t,
                        const std::unordered_map<TermVariable*, std::vector<Term*>>& defs,
                        const std::unordered_set<TermVariable*>& stop_vars);

// Lightweight Boolean-unit propagator over clause constraints to recover implied
// scalar exit conditions (like `(not (= flag 0))`, `(= flag 0)`) from SeaHorn-style control flags.
void extract_implied_exit_conds(Theory& th,
                                Term* constraint,
                                const std::unordered_map<TermVariable*, std::vector<Term*>>& defs,
                                const std::unordered_set<TermVariable*>& body_arg_vars,
                                const std::unordered_map<TermVariable*, Term*>& bvar_to_canon,
                                std::vector<Term*>& out_conds) {
    if (!constraint) return;
    std::vector<Term*> conjs;
    flatten_conjunction(constraint, conjs);

    std::unordered_map<TermVariable*, bool> bvals;
    std::vector<Term*> implied_atoms;
    TermSet seen_atom;

    auto record_bool_val = [&](TermVariable* v, bool val) -> bool {
        auto it = bvals.find(v);
        if (it == bvals.end()) { bvals[v] = val; return true; }
        return false;
    };

    auto eval_lit = [&](Term* t, int& out_val) {
        t = strip_annotations(t);
        bool neg = false;
        while (t && t->is_application() && t->as_app()->function()->name() == smtlib::NOT &&
               t->as_app()->num_params() == 1) {
            neg = !neg;
            t = strip_annotations(t->as_app()->param(0));
        }
        if (t == th.true_term()) { out_val = neg ? 0 : 1; return; }
        if (t == th.false_term()) { out_val = neg ? 1 : 0; return; }
        if (t->is_variable()) {
            auto it = bvals.find(t->as_var());
            if (it != bvals.end()) {
                out_val = (it->second ^ neg) ? 1 : 0;
                return;
            }
        }
        out_val = -1;
    };

    auto assert_unit = [&](Term* t) -> bool {
        bool changed = false;
        std::vector<Term*> flat;
        flatten_conjunction(t, flat);
        for (Term* u : flat) {
            u = strip_annotations(u);
            if (!u) continue;
            if (u->is_variable() && u->sort()->is_bool_sort()) {
                if (record_bool_val(u->as_var(), true)) changed = true;
            } else if (u->is_application() && u->as_app()->function()->name() == smtlib::NOT &&
                       u->as_app()->num_params() == 1) {
                Term* sub = strip_annotations(u->as_app()->param(0));
                if (sub->is_variable() && sub->sort()->is_bool_sort()) {
                    if (record_bool_val(sub->as_var(), false)) changed = true;
                } else if (seen_atom.insert(u).second) {
                    implied_atoms.push_back(u);
                }
            } else if (u->is_application() && u->as_app()->function()->name() == smtlib::EQUALS &&
                       u->as_app()->num_params() == 2) {
                Term* a = strip_annotations(u->as_app()->param(0));
                Term* b = strip_annotations(u->as_app()->param(1));
                if (a->is_variable() && b == th.true_term()) {
                    if (record_bool_val(a->as_var(), true)) changed = true;
                } else if (a->is_variable() && b == th.false_term()) {
                    if (record_bool_val(a->as_var(), false)) changed = true;
                } else if (b->is_variable() && a == th.true_term()) {
                    if (record_bool_val(b->as_var(), true)) changed = true;
                } else if (b->is_variable() && a == th.false_term()) {
                    if (record_bool_val(b->as_var(), false)) changed = true;
                } else if (a->is_variable() && a->sort()->is_bool_sort() && b->sort()->is_bool_sort()) {
                    if (auto it = bvals.find(a->as_var()); it != bvals.end()) {
                        Term* eff = it->second ? b : th.mk_not(b);
                        if (seen_atom.insert(eff).second) implied_atoms.push_back(eff);
                    }
                } else if (b->is_variable() && b->sort()->is_bool_sort() && a->sort()->is_bool_sort()) {
                    if (auto it = bvals.find(b->as_var()); it != bvals.end()) {
                        Term* eff = it->second ? a : th.mk_not(a);
                        if (seen_atom.insert(eff).second) implied_atoms.push_back(eff);
                    }
                } else if (seen_atom.insert(u).second) {
                    implied_atoms.push_back(u);
                }
            } else if (seen_atom.insert(u).second) {
                implied_atoms.push_back(u);
            }
        }
        return changed;
    };

    for (int pass = 0; pass < 8; ++pass) {
        bool changed = false;
        for (Term* c : conjs) {
            c = strip_annotations(c);
            if (!c->is_application()) {
                if (assert_unit(c)) changed = true;
                continue;
            }
            auto* app = c->as_app();
            if (app->function()->name() != smtlib::OR) {
                if (assert_unit(c)) changed = true;
                continue;
            }
            Term* open_lit = nullptr;
            int open_cnt = 0;
            bool satisfied = false;
            for (Term* d : app->parameters()) {
                int v = -1;
                eval_lit(d, v);
                if (v == 1) { satisfied = true; break; }
                if (v == -1) { open_lit = d; ++open_cnt; }
            }
            if (!satisfied && open_cnt == 1 && open_lit) {
                if (assert_unit(open_lit)) changed = true;
            }
        }
        if (!changed) break;
    }

    // Collect pure canonical scalar conditions (e.g. `(= flag 0)`, `(not (= flag 0))`).
    TermSet seen_out;
    for (Term* a : implied_atoms) {
        a = simplify_chc_term(th, a);
        if (!a || a == th.true_term() || a == th.false_term()) continue;
        // Look for `(= x c)` or `(not (= x c))` over Int
        bool neg = false;
        Term* core = strip_annotations(a);
        while (core && core->is_application() && core->as_app()->function()->name() == smtlib::NOT &&
               core->as_app()->num_params() == 1) {
            neg = !neg;
            core = strip_annotations(core->as_app()->param(0));
        }
        if (!core || !core->is_application() || core->as_app()->num_params() != 2) continue;
        std::string_view nm = core->as_app()->function()->name();
        if (nm != smtlib::EQUALS) continue;
        if (!core->as_app()->param(0)->sort()->real_sort()->is_int_sort()) continue;

        Term* r0 = simplify_div_mul_cancel(th, resolve_local_def(th, core->as_app()->param(0), defs, body_arg_vars));
        Term* r1 = simplify_div_mul_cancel(th, resolve_local_def(th, core->as_app()->param(1), defs, body_arg_vars));
        Term* m0 = simplify_chc_term(th, substitute_term(th, r0, bvar_to_canon));
        Term* m1 = simplify_chc_term(th, substitute_term(th, r1, bvar_to_canon));
        if (!m0 || !m1 || m0 == m1) continue;
        bool pure = true;
        auto check_pure = [&](Term* mt) {
            for (TermVariable* fv : mt->free_vars()) {
                bool in_canon = false;
                for (const auto& [_, cv] : bvar_to_canon) {
                    if (cv == fv) { in_canon = true; break; }
                }
                if (!in_canon) { pure = false; break; }
            }
        };
        check_pure(m0);
        check_pure(m1);
        if (!pure) continue;
        // Only keep informative scalar conditions (at least one variable, and constant or variable on other side)
        if (m0->free_vars().empty() && m1->free_vars().empty()) continue;
        Term* eq = th.mk_eq(m0, m1);
        Term* cond = simplify_chc_term(th, neg ? th.mk_not(eq) : eq);
        if (cond && cond != th.true_term() && cond != th.false_term() && seen_out.insert(cond).second) {
            out_conds.push_back(cond);
        }
    }
}

// Extract equality definitions `var = rhs` from a clause constraint, including inside
// Boolean-guarded implications `(or (not flag) ... (= var rhs))`.
void extract_guarded_eqs(Term* constraint,
                         std::unordered_map<TermVariable*, std::vector<Term*>>& out_defs) {
    if (!constraint) return;
    std::vector<Term*> conjs;
    flatten_conjunction(constraint, conjs);

    auto record_eq = [&](Term* a, Term* b) {
        a = strip_annotations(a);
        b = strip_annotations(b);
        if (a->is_variable() && !term_contains_var(b, a->as_var())) {
            out_defs[a->as_var()].push_back(b);
        }
        if (b->is_variable() && !term_contains_var(a, b->as_var())) {
            out_defs[b->as_var()].push_back(a);
        }
    };

    for (Term* c : conjs) {
        c = strip_annotations(c);
        if (!c->is_application()) continue;
        auto* app = c->as_app();
        std::string_view nm = app->function()->name();
        if (nm == smtlib::EQUALS && app->num_params() == 2) {
            record_eq(app->param(0), app->param(1));
        } else if (nm == smtlib::OR) {
            // Check `(or (not flag) ... (= var rhs))`
            for (Term* d : app->parameters()) {
                d = strip_annotations(d);
                if (d->is_application() && d->as_app()->function()->name() == smtlib::EQUALS &&
                    d->as_app()->num_params() == 2) {
                    record_eq(d->as_app()->param(0), d->as_app()->param(1));
                }
            }
        }
    }
}

// Resolve a local variable chain `v -> v1 -> ... -> expr` through `defs` using cycle-free DFS
// with a visited set, stopping at any variable in `stop_vars` (relation body-arg variables).
Term* resolve_local_def(Theory& th,
                        Term* t,
                        const std::unordered_map<TermVariable*, std::vector<Term*>>& defs,
                        const std::unordered_set<TermVariable*>& stop_vars,
                        std::unordered_set<TermVariable*>& visiting,
                        int depth = 0) {
    t = strip_annotations(t);
    if (!t || depth > 12) return t;
    if (t->is_variable()) {
        TermVariable* tv = t->as_var();
        if (stop_vars.count(tv) || !visiting.insert(tv).second) return t;
        auto it = defs.find(tv);
        Term* best = t;
        if (it != defs.end()) {
            // Priority 1: direct stop_var
            for (Term* cand : it->second) {
                if (cand->is_variable() && stop_vars.count(cand->as_var())) {
                    visiting.erase(tv);
                    return cand;
                }
            }
            // Priority 2: non-variable compound expression (e.g. (+ 1 E), (store C D O), (+ L E))
            for (Term* cand : it->second) {
                if (cand->is_application() || cand->is_constant()) {
                    Term* r = resolve_local_def(th, cand, defs, stop_vars, visiting, depth + 1);
                    visiting.erase(tv);
                    return r;
                }
            }
            // Priority 3: follow another unvisited variable (avoiding ping-pong cycles!)
            for (Term* cand : it->second) {
                if (cand->is_variable() && !visiting.count(cand->as_var())) {
                    Term* r = resolve_local_def(th, cand, defs, stop_vars, visiting, depth + 1);
                    if (r != cand) {
                        best = r;
                        break;
                    }
                    if (r->is_variable() && stop_vars.count(r->as_var())) {
                        best = r;
                        break;
                    }
                }
            }
        }
        visiting.erase(tv);
        return best;
    }
    if (t->is_application()) {
        auto* app = t->as_app();
        std::vector<Term*> nps;
        nps.reserve(app->num_params());
        bool ch = false;
        for (Term* p : app->parameters()) {
            Term* np = resolve_local_def(th, p, defs, stop_vars, visiting, depth + 1);
            if (np != p) ch = true;
            nps.push_back(np);
        }
        return ch ? th.term(app->function(), nps) : t;
    }
    return t;
}

Term* resolve_local_def(Theory& th,
                        Term* t,
                        const std::unordered_map<TermVariable*, std::vector<Term*>>& defs,
                        const std::unordered_set<TermVariable*>& stop_vars) {
    std::unordered_set<TermVariable*> visiting;
    return simplify_div_mul_cancel(th, resolve_local_def(th, t, defs, stop_vars, visiting, 0));
}

std::vector<RelArrayMeta> analyze_relations(Theory& th,
                                            const ChcProblem& prob,
                                            const std::vector<Term*>& simp_constraints) {
    const uint32_t num_rels = static_cast<uint32_t>(prob.rels.size());
    std::vector<RelArrayMeta> metas(num_rels);
    Sort* is = th.int_sort();
    Sort* i2[2] = {is, is};
    FunctionSymbol* leq_f = th.get_function(smtlib::LEQ, i2);
    FunctionSymbol* lt_f = th.get_function(smtlib::LT, i2);
    FunctionSymbol* plus_f = th.get_function(smtlib::PLUS, i2);
    FunctionSymbol* minus_f = th.get_function(smtlib::MINUS, i2);
    FunctionSymbol* mul_f = th.get_function(smtlib::MUL, i2);
    FunctionSymbol* mod_f = th.get_function(smtlib::MOD, i2);

    auto get_cc = [&](const HornClause& c) -> Term* {
        return (c.id < simp_constraints.size() && simp_constraints[c.id]) ? simp_constraints[c.id] : c.constraint;
    };

    for (uint32_t r = 0; r < num_rels; ++r) {
        const auto& rel = prob.rels[r];
        for (uint32_t i = 0; i < rel.arity(); ++i) {
            Sort* rs = rel.arg_sorts[i]->real_sort();
            if (rs->is_array_sort()) metas[r].arr_params.push_back(i);
            else if (rs->is_int_sort()) metas[r].int_params.push_back(i);
        }
    }

    // Analyze each clause for self-loop counters, store/select index patterns, and inter-rel maps.
    for (const HornClause& c : prob.clauses) {
        if (!c.head.has_value() || c.body.size() != 1) continue;
        uint32_t hr = c.head->rel_id;
        uint32_t br = c.body[0].rel_id;
        const auto& hparams = prob.rels[hr].canonical_params;
        const auto& bparams = prob.rels[br].canonical_params;
        Term* cc = get_cc(c);

        std::unordered_map<TermVariable*, std::vector<Term*>> defs;
        extract_guarded_eqs(cc, defs);

        std::unordered_set<TermVariable*> body_arg_vars;
        std::unordered_map<TermVariable*, Term*> bvar_to_canon;
        for (size_t i = 0; i < c.body[0].args.size() && i < bparams.size(); ++i) {
            Term* ba = strip_annotations(c.body[0].args[i]);
            if (ba->is_variable()) {
                body_arg_vars.insert(ba->as_var());
                bvar_to_canon[ba->as_var()] = bparams[i];
            }
        }

        if (hr != br) {
            // Inter-relation transition: record head_param -> body_param mapping.
            RelArrayMeta::IncomingMap imap;
            imap.clause_id = c.id;
            imap.body_rel = br;
            for (size_t i = 0; i < c.head->args.size() && i < hparams.size(); ++i) {
                Term* res = resolve_local_def(th, c.head->args[i], defs, body_arg_vars);
                Term* mapped = substitute_term(th, res, bvar_to_canon);
                imap.head_to_body_arg[hparams[i]] = simplify_chc_term(th, mapped);
            }
            // Extract implied scalar exit conditions (e.g. `flag != 0`, `flag = 0`).
            extract_implied_exit_conds(th, cc, defs, body_arg_vars, bvar_to_canon, imap.exit_conds);

            std::unordered_set<TermVariable*> bcanon_set(bparams.begin(), bparams.end());
            auto is_pure_bterm = [&](Term* mt) -> bool {
                if (!mt) return false;
                for (TermVariable* fv : mt->free_vars()) {
                    if (!bcanon_set.count(fv)) return false;
                }
                return true;
            };
            auto is_good_bound_expr = [&](Term* mt) -> bool {
                if (!is_pure_bterm(mt)) return false;
                if (mt->is_variable()) return true;
                if (mt->is_constant() && mt->as_const()->is_numeral()) {
                    return mt->as_const()->as_bigint() > BigInt(0);
                }
                if (mt->is_application() && mt->as_app()->function()->name() == smtlib::DIV &&
                    mt->as_app()->num_params() == 2) {
                    return true;
                }
                return false;
            };

            // Scan exit comparisons like `(<= bound counter)` in constraint (resolving `(div (* c x) c)`!)
            std::unordered_set<Term*, TermPtrHash, TermPtrEq> vis;
            std::vector<Term*> stk{cc};
            while (!stk.empty()) {
                Term* t = strip_annotations(stk.back());
                stk.pop_back();
                if (!t || !vis.insert(t).second || !t->is_application()) continue;
                auto* app = t->as_app();
                std::string_view nm = app->function()->name();
                if ((nm == smtlib::LEQ || nm == smtlib::LT || nm == smtlib::GEQ || nm == smtlib::GT ||
                     nm == smtlib::EQUALS) && app->num_params() == 2 &&
                    app->param(0)->sort()->real_sort()->is_int_sort()) {
                    Term* a0 = simplify_chc_term(
                        th, substitute_term(th, resolve_local_def(th, app->param(0), defs, body_arg_vars), bvar_to_canon));
                    Term* a1 = simplify_chc_term(
                        th, substitute_term(th, resolve_local_def(th, app->param(1), defs, body_arg_vars), bvar_to_canon));
                    if (a0 != a1) {
                        if (a0->is_variable() && bcanon_set.count(a0->as_var()) && is_good_bound_expr(a1)) {
                            imap.exit_bound_pairs.emplace_back(a0->as_var(), a1);
                        }
                        if (a1->is_variable() && bcanon_set.count(a1->as_var()) && is_good_bound_expr(a0)) {
                            imap.exit_bound_pairs.emplace_back(a1->as_var(), a0);
                        }
                    }
                }
                for (Term* p : app->parameters()) stk.push_back(p);
            }
            metas[hr].incoming_maps.push_back(std::move(imap));
            continue;
        }

        // Self-loop on relation `hr`!
        RelArrayMeta& meta = metas[hr];
        auto push_unique_var = [](std::vector<TermVariable*>& vec, TermVariable* v) {
            if (v && std::find(vec.begin(), vec.end(), v) == vec.end()) vec.push_back(v);
        };
        auto push_unique_term = [](std::vector<Term*>& vec, Term* t) {
            if (t && std::find(vec.begin(), vec.end(), t) == vec.end()) vec.push_back(t);
        };
        std::unordered_set<TermVariable*> hcanon_set(hparams.begin(), hparams.end());
        auto is_good_self_bound = [&](Term* mt) -> bool {
            if (!mt) return false;
            for (TermVariable* fv : mt->free_vars()) {
                if (!hcanon_set.count(fv)) return false;
            }
            if (mt->is_variable()) return true;
            if (mt->is_constant() && mt->as_const()->is_numeral()) {
                return mt->as_const()->as_bigint() > BigInt(0);
            }
            if (mt->is_application() && mt->as_app()->function()->name() == smtlib::DIV &&
                mt->as_app()->num_params() == 2) {
                return true;
            }
            return false;
        };

        // 1. Detect counters: head_arg[i] resolves to `body_arg[i] + c` (c != 0)
        for (uint32_t pi : meta.int_params) {
            Term* ha = resolve_local_def(th, c.head->args[pi], defs, body_arg_vars);
            Term* hc = simplify_chc_term(th, substitute_term(th, ha, bvar_to_canon));
            SMTAffineTerm aff = SMTAffineTerm::from_term(hc);
            if (aff.num_summands() == 1 && !aff.constant().is_zero() && aff.constant().is_integral()) {
                for (const auto& se : aff.summands()) {
                    if (se.key == hparams[pi] && se.value == Rational::one()) {
                        push_unique_var(meta.counters, hparams[pi]);
                        BigInt step_abs = aff.constant().numerator().abs();
                        if (step_abs > BigInt(1) && step_abs <= BigInt(64)) {
                            int64_t st = step_abs.to_i64();
                            if (std::find(meta.strides.begin(), meta.strides.end(), st) == meta.strides.end()) {
                                meta.strides.push_back(st);
                            }
                            meta.counter_steps.emplace_back(hparams[pi], st);
                        }
                    }
                }
            }
        }

        // 2. Detect base pointers, strides, bounds, and paired-array writes from store/select in constraint.
        struct WriteInfo {
            TermVariable* arr = nullptr;
            Term* idx_canon = nullptr;
        };
        std::vector<WriteInfo> writes;

        TermSet vis;
        std::vector<Term*> stk{cc};
        for (Term* ha : c.head->args) stk.push_back(ha);
        while (!stk.empty()) {
            Term* t = strip_annotations(stk.back());
            stk.pop_back();
            if (!t || !vis.insert(t).second || !t->is_application()) continue;
            auto* app = t->as_app();
            std::string_view nm = app->function()->name();
            if ((nm == smtlib::STORE && app->num_params() == 3) ||
                (nm == smtlib::SELECT && app->num_params() == 2)) {
                Term* arr_res = resolve_local_def(th, app->param(0), defs, body_arg_vars);
                Term* idx_res = resolve_local_def(th, app->param(1), defs, body_arg_vars);
                Term* arr_c = substitute_term(th, arr_res, bvar_to_canon);
                Term* idx_c = simplify_chc_term(th, substitute_term(th, idx_res, bvar_to_canon));

                if (nm == smtlib::STORE && arr_c->is_variable() &&
                    arr_c->sort()->real_sort()->is_array_sort() && hcanon_set.count(arr_c->as_var())) {
                    push_unique_var(meta.written_arrs, arr_c->as_var());
                }

                if (idx_c->sort()->real_sort()->is_int_sort()) {
                    SMTAffineTerm iaff = SMTAffineTerm::from_term(idx_c);
                    for (const auto& se : iaff.summands()) {
                        if (!se.key->is_variable()) continue;
                        TermVariable* tv = se.key->as_var();
                        bool is_ctr = std::find(meta.counters.begin(), meta.counters.end(), tv) != meta.counters.end();
                        if (is_ctr && se.value.is_integral()) {
                            BigInt av = se.value.numerator().abs();
                            if (av > BigInt(1) && av <= BigInt(64)) {
                                int64_t st = av.to_i64();
                                if (std::find(meta.strides.begin(), meta.strides.end(), st) == meta.strides.end()) {
                                    meta.strides.push_back(st);
                                }
                            }
                        } else if (!is_ctr && se.value == Rational::one() && hcanon_set.count(tv)) {
                            push_unique_var(meta.base_ptrs, tv);
                        }
                    }
                    if (arr_c->is_variable() && arr_c->sort()->real_sort()->is_array_sort()) {
                        writes.push_back(WriteInfo{arr_c->as_var(), idx_c});
                    }
                }
            } else if ((nm == smtlib::LEQ || nm == smtlib::LT || nm == smtlib::GEQ || nm == smtlib::GT) &&
                       app->num_params() == 2 && app->param(0)->sort()->real_sort()->is_int_sort()) {
                Term* a0 = simplify_chc_term(
                    th, substitute_term(th, resolve_local_def(th, app->param(0), defs, body_arg_vars), bvar_to_canon));
                Term* a1 = simplify_chc_term(
                    th, substitute_term(th, resolve_local_def(th, app->param(1), defs, body_arg_vars), bvar_to_canon));
                if (a0 != a1) {
                    bool c0 = a0->is_variable() &&
                              std::find(meta.counters.begin(), meta.counters.end(), a0->as_var()) != meta.counters.end();
                    bool c1 = a1->is_variable() &&
                              std::find(meta.counters.begin(), meta.counters.end(), a1->as_var()) != meta.counters.end();
                    if (c0 && !c1 && is_good_self_bound(a1)) push_unique_term(meta.bounds, a1);
                    if (c1 && !c0 && is_good_self_bound(a0)) push_unique_term(meta.bounds, a0);
                }
            }
            for (Term* p : app->parameters()) stk.push_back(p);
        }

        // 3. Detect paired array index relations (shift or reverse) from writes/reads in the same loop.
        for (size_t i = 0; i < writes.size(); ++i) {
            for (size_t j = i + 1; j < writes.size(); ++j) {
                if (writes[i].arr == writes[j].arr) continue;
                SMTAffineTerm d = SMTAffineTerm::from_term(writes[j].idx_canon);
                d.add(Rational::mone(), SMTAffineTerm::from_term(writes[i].idx_canon));
                bool mentions_ctr = false;
                for (TermVariable* ctr : meta.counters) {
                    for (const auto& se : d.summands()) {
                        if (se.key == ctr) mentions_ctr = true;
                    }
                }
                if (!mentions_ctr) {
                    meta.paired_arrays.push_back(PairedArrayRelation{
                        writes[i].arr, writes[j].arr, false, simplify_chc_term(th, d.to_term(th, is))});
                    continue;
                }
                SMTAffineTerm s = SMTAffineTerm::from_term(writes[j].idx_canon);
                s.add(Rational::one(), SMTAffineTerm::from_term(writes[i].idx_canon));
                bool sum_mentions_ctr = false;
                for (TermVariable* ctr : meta.counters) {
                    for (const auto& se : s.summands()) {
                        if (se.key == ctr) sum_mentions_ctr = true;
                    }
                }
                if (!sum_mentions_ctr) {
                    meta.paired_arrays.push_back(PairedArrayRelation{
                        writes[i].arr, writes[j].arr, true, simplify_chc_term(th, s.to_term(th, is))});
                }
            }
        }
    }

    // Build candidate RangeGuards per relation (also propagating base/bounds from incoming relations).
    for (uint32_t r = 0; r < num_rels; ++r) {
        RelArrayMeta& meta = metas[r];
        if (meta.arr_params.empty()) continue;

        // Also scan all clauses touching `r` for `(+ base var)` patterns in select/store.
        std::unordered_set<TermVariable*> rcanon_set(
            prob.rels[r].canonical_params.begin(), prob.rels[r].canonical_params.end());
        for (const HornClause& c : prob.clauses) {
            Term* cc = get_cc(c);
            for (const RelApp& b : c.body) {
                if (b.rel_id != r) continue;
                std::unordered_map<TermVariable*, std::vector<Term*>> defs;
                extract_guarded_eqs(cc, defs);
                std::unordered_set<TermVariable*> bvars;
                std::unordered_map<TermVariable*, Term*> b2c;
                for (size_t i = 0; i < b.args.size() && i < prob.rels[r].canonical_params.size(); ++i) {
                    Term* ba = strip_annotations(b.args[i]);
                    if (ba->is_variable()) {
                        bvars.insert(ba->as_var());
                        b2c[ba->as_var()] = prob.rels[r].canonical_params[i];
                    }
                }
                TermSet vis;
                std::vector<Term*> stk{cc};
                while (!stk.empty()) {
                    Term* t = strip_annotations(stk.back());
                    stk.pop_back();
                    if (!t || !vis.insert(t).second || !t->is_application()) continue;
                    auto* app = t->as_app();
                    if ((app->function()->name() == smtlib::SELECT && app->num_params() == 2) ||
                        (app->function()->name() == smtlib::STORE && app->num_params() == 3)) {
                        Term* ir = resolve_local_def(th, app->param(1), defs, bvars);
                        Term* ic = simplify_chc_term(th, substitute_term(th, ir, b2c));
                        if (ic->sort()->real_sort()->is_int_sort()) {
                            SMTAffineTerm iaff = SMTAffineTerm::from_term(ic);
                            for (const auto& se : iaff.summands()) {
                                if (!se.key->is_variable()) continue;
                                TermVariable* tv = se.key->as_var();
                                if (!rcanon_set.count(tv)) continue;
                                bool is_c = std::find(meta.counters.begin(), meta.counters.end(), tv) != meta.counters.end();
                                if (!is_c && se.value == Rational::one()) {
                                    if (std::find(meta.base_ptrs.begin(), meta.base_ptrs.end(), tv) == meta.base_ptrs.end()) {
                                        meta.base_ptrs.push_back(tv);
                                    }
                                }
                            }
                        }
                    }
                    for (Term* p : app->parameters()) stk.push_back(p);
                }
            }
        }

        // Deduplicate & construct candidate guards.
        TermVariable* qv = th.create_fresh_term_variable("q", is);
        TermSet seen_g;
        auto add_rg = [&](Term* g, Term* base, Term* upper, int64_t stride = 1) {
            g = simplify_chc_term(th, g);
            if (!g || !seen_g.insert(g).second) return;
            if (meta.range_guards.size() >= 64) return;
            meta.range_guards.push_back(RangeGuard{qv, g, base, upper, stride});
        };

        Term* zero = th.numeral(0, is);
        // Priority 1: Base-pointer + bound/counter half-open intervals `[base, base + hi)`
        // Put bounds (`P`/`N`/`100000`/`(div N 2)`) BEFORE counters (`E`/`G`) so full-range
        // invariants are tested before partial-checked-prefix invariants on checking loops!
        std::vector<Term*> uppers;
        for (Term* b : meta.bounds) uppers.push_back(b);
        for (TermVariable* c : meta.counters) {
            if (std::find(uppers.begin(), uppers.end(), static_cast<Term*>(c)) == uppers.end()) {
                uppers.push_back(c);
            }
        }
        // Include remaining Int params as fallback bounds (up to 4) if bounds is empty
        if (uppers.size() < 4) {
            for (uint32_t pi : meta.int_params) {
                TermVariable* p = prob.rels[r].canonical_params[pi];
                if (std::find(meta.base_ptrs.begin(), meta.base_ptrs.end(), p) != meta.base_ptrs.end()) continue;
                if (std::find(uppers.begin(), uppers.end(), static_cast<Term*>(p)) == uppers.end()) {
                    uppers.push_back(p);
                    if (uppers.size() >= 5) break;
                }
            }
        }

        for (TermVariable* base : meta.base_ptrs) {
            for (Term* hi : uppers) {
                if (static_cast<Term*>(base) == hi) continue;
                Term* hi_end = th.term(plus_f, base, hi);
                add_rg(th.mk_and(th.term(leq_f, base, qv), th.term(lt_f, qv, hi_end)), base, hi, 1);
                for (int64_t st : meta.strides) {
                    if (st <= 1) continue;
                    Term* st_t = th.numeral(st, is);
                    Term* mod_eq = th.mk_eq(th.term(mod_f, th.term(minus_f, qv, base), st_t), zero);
                    // Both counter-stepped `[base, base + hi)` AND scaled `[base, base + st * hi)`!
                    add_rg(th.mk_and(std::array<Term*, 3>{
                               th.term(leq_f, base, qv), th.term(lt_f, qv, hi_end), mod_eq}),
                           base, hi, st);
                    Term* hi_st = th.term(plus_f, base, th.term(mul_f, st_t, hi));
                    add_rg(th.mk_and(std::array<Term*, 3>{
                               th.term(leq_f, base, qv), th.term(lt_f, qv, hi_st), mod_eq}),
                           base, hi, st);
                }
            }
        }
        // Priority 2: Direct `[0, hi)` and `[0, hi]` intervals
        for (Term* hi : uppers) {
            add_rg(th.mk_and(th.term(leq_f, zero, qv), th.term(lt_f, qv, hi)), nullptr, hi, 1);
            for (int64_t st : meta.strides) {
                if (st <= 1) continue;
                Term* st_t = th.numeral(st, is);
                Term* mod_eq = th.mk_eq(th.term(mod_f, qv, st_t), zero);
                add_rg(th.mk_and(std::array<Term*, 3>{
                           th.term(leq_f, zero, qv), th.term(lt_f, qv, hi), mod_eq}),
                       nullptr, hi, st);
            }
        }
        for (TermVariable* base : meta.base_ptrs) {
            for (Term* hi : uppers) {
                if (static_cast<Term*>(base) == hi) continue;
                Term* hi_end = th.term(plus_f, base, hi);
                add_rg(th.mk_and(th.term(leq_f, base, qv), th.term(leq_f, qv, hi_end)), base, hi, 1);
            }
        }
        // Priority 3: Tail intervals `[base + ctr, base + bound)` (for decrementing / in-place loops)
        for (TermVariable* base : meta.base_ptrs) {
            for (TermVariable* ctr : meta.counters) {
                for (Term* bnd : meta.bounds) {
                    if (static_cast<Term*>(ctr) == bnd || static_cast<Term*>(base) == bnd || base == ctr) continue;
                    add_rg(th.mk_and(th.term(leq_f, th.term(plus_f, base, ctr), qv),
                                     th.term(lt_f, qv, th.term(plus_f, base, bnd))),
                           base, bnd, 1);
                }
            }
        }
    }

    return metas;
}

// =========================================================================
// Main Quic3 Engine State
// =========================================================================

struct LemmaRec {
    Term* formula = nullptr;
    uint32_t max_level = 1; // 1..N or INF_LEVEL
    bool is_quant = false;
};

struct PobNode {
    uint32_t id = 0;
    uint32_t rel_id = 0;
    uint32_t level = 0;
    uint32_t depth = 0;
    Term* cube = nullptr;
    // Derivation parent link for exact UNSAT counterexample reconstruction
    uint32_t parent_pob = UINT32_MAX;
    uint32_t via_clause = UINT32_MAX;
    size_t via_slot = 0;
    uint32_t reach_node = UINT32_MAX; // Populated when proven reachable (nonlinear Must-summary)
    uint32_t expand_count = 0;
    bool closed = false;
};

struct ReachNode {
    uint32_t id = 0;
    uint32_t rel_id = 0;
    uint32_t clause_id = 0;
    Term* fact_cube = nullptr;      // Sound reachable under-approximation cube over rel's canonical params
    std::vector<uint32_t> children; // ReachNode IDs, one per body slot of `clause_id`
};

struct CachedFrameSolver {
    std::unique_ptr<ChcWorkerSolver> worker;
    size_t synced_lemmas = 0;
    std::vector<std::pair<size_t, Term*>> lemma_acts; // (lemma_idx, worker activation lit)
    uint32_t queries = 0;
    bool always_unsat = false;
};

struct CachedClauseSolver {
    std::unique_ptr<ChcWorkerSolver> worker;
    std::vector<size_t> synced_body;
    std::vector<std::vector<std::pair<size_t, Term*>>> body_acts;
    uint32_t queries = 0;
    bool always_unsat = false;
    bool checked_out = false;
};

struct ActiveModelLease {
    ChcWorkerSolver* worker = nullptr;
    CachedClauseSolver* owner = nullptr;
    bool owns_standalone = false;
    std::unique_ptr<ChcWorkerSolver> standalone;

    ActiveModelLease() = default;
    ActiveModelLease(ActiveModelLease&& o) noexcept { *this = std::move(o); }
    ActiveModelLease& operator=(ActiveModelLease&& o) noexcept {
        if (this != &o) {
            release();
            worker = o.worker;
            owner = o.owner;
            owns_standalone = o.owns_standalone;
            standalone = std::move(o.standalone);
            o.worker = nullptr;
            o.owner = nullptr;
            o.owns_standalone = false;
        }
        return *this;
    }
    ActiveModelLease(const ActiveModelLease&) = delete;
    ActiveModelLease& operator=(const ActiveModelLease&) = delete;
    ~ActiveModelLease() { release(); }

    void release() {
        if (worker && !owns_standalone) {
            worker->pop(1);
            if (owner) owner->checked_out = false;
        }
        worker = nullptr;
        owner = nullptr;
        owns_standalone = false;
        standalone.reset();
    }
    explicit operator bool() const noexcept { return worker != nullptr; }
    ChcWorkerSolver& operator*() const noexcept { return *worker; }
    ChcWorkerSolver* operator->() const noexcept { return worker; }
};

struct PobOrder {
    const std::vector<PobNode>* pobs = nullptr;
    bool operator()(uint32_t a, uint32_t b) const noexcept {
        const PobNode& pa = (*pobs)[a];
        const PobNode& pb = (*pobs)[b];
        if (pa.level != pb.level) return pa.level > pb.level;
        return pa.depth < pb.depth;
    }
};

struct ArraySample {
    Term* lemma = nullptr;
    Term* idx_term = nullptr;
    Term* arr_var = nullptr;
    Term* prop_body = nullptr; // with index replaced by placeholder
    std::vector<Term*> side_lits;
};

class QuantArrayEngine {
public:
    QuantArrayEngine(const ChcProblem& prob,
                     const QuantArrayConfig& cfg,
                     const TimeoutHandler* timeout)
        : prob_(prob),
          th_(*prob.th),
          cfg_(cfg),
          timeout_(timeout),
          num_rels_(static_cast<uint32_t>(prob.rels.size())),
          pure_bv_(prob.has_bv() && !prob.has_ints() && !prob.has_reals() && !prob.has_datatypes()),
          head_clauses_(num_rels_),
          succ_rels_(num_rels_),
          simp_constraints_(prob.clauses.size(), nullptr),
          lemmas_(num_rels_),
          lemma_idx_(num_rels_),
          samples_(num_rels_),
          spec_tried_epoch_(num_rels_),
          rel_epoch_(num_rels_, 1),
          failed_ground_epoch_(num_rels_),
          failed_quant_epoch_(num_rels_),
          reach_by_rel_(num_rels_),
          frame_solvers_(num_rels_),
          clause_solvers_(prob.clauses.size()) {
        for (const HornClause& c : prob_.clauses) {
            simp_constraints_[c.id] = simplify_clause_constraint(th_, c);
            if (c.is_query()) {
                query_clauses_.push_back(c.id);
            } else {
                uint32_t hr = c.head->rel_id;
                head_clauses_[hr].push_back(c.id);
                for (const RelApp& b : c.body) {
                    auto& sv = succ_rels_[b.rel_id];
                    if (std::find(sv.begin(), sv.end(), hr) == sv.end()) sv.push_back(hr);
                }
            }
        }
        metas_ = analyze_relations(th_, prob_, simp_constraints_);
    }

    QuantArrayResult run() {
        QuantArrayResult res;

        if (!prob_.has_queries()) {
            ChcSolution sol;
            for (const RelSym& r : prob_.rels) {
                sol.set(r.id, r.fn, r.canonical_params, th_.true_term());
            }
            std::string verr;
            if (!cfg_.verify_final || ChcVerifier::verify_solution(prob_, sol, verr, timeout_, cfg_.sat_solver)) {
                res.status = LBool::SAT;
                res.solution = std::move(sol);
            } else {
                res.status = LBool::UNKNOWN;
                res.reason_unknown = verr;
            }
            return res;
        }

        // Seed simple verified inductive ground scalar invariants (e.g., L > 0, E >= 0, P > 0)
        // and verified loop-write quantified invariants (with topological forward propagation).
        seed_inductive_scalar_bounds();
        if (cfg_.use_quant_gen) {
            seed_loop_write_quant_invariants();
        }

        for (uint32_t level = 1; level <= cfg_.max_level; ++level) {
            if (is_cancelled()) {
                res.reason_unknown = "timeout";
                return res;
            }
            res.max_level_reached = level;

            // 1. Check all query clauses at `level`; block any reachable error POBs!
            bool progress_ok = true;
            bool queries_blocked = false;
            for (uint32_t q_iter = 0; q_iter < cfg_.max_pobs; ++q_iter) {
                if (is_cancelled()) {
                    res.reason_unknown = "timeout";
                    return res;
                }
                bool any_query_sat = false;
                for (uint32_t qcid : query_clauses_) {
                    const HornClause& qc = prob_.clauses[qcid];
                    if (qc.body.empty()) {
                        // Direct fact query `constraint => false`
                        ChcWorkerSolver w(th_, worker_mode(), 0, timeout_, cfg_.sat_solver);
                        w.assert_formula(clause_constraint(qc));
                        if (w.check_sat() == LBool::SAT) {
                            ChcCounterexample cex;
                            cex.valid = true;
                            cex.root = 0;
                            cex.nodes.push_back(CexNode{0, qcid, std::nullopt, {}, {}});
                            std::string verr;
                            if (ChcVerifier::verify_counterexample(prob_, cex, verr, timeout_, cfg_.sat_solver, &cex)) {
                                res.status = LBool::UNSAT;
                                res.cex = std::move(cex);
                                return res;
                            }
                        }
                        continue;
                    }

                    ActiveModelLease sat_lease;
                    std::vector<size_t> unused_core;
                    LBool qr = check_clause_ground(qc, level, {}, false, unused_core, &sat_lease);
                    if (qr == LBool::UNSAT) continue;
                    if (qr == LBool::UNKNOWN) {
                        res.reason_unknown = "smt-unknown";
                        return res;
                    }

                    any_query_sat = true;
                    // Check which body slots of `qc` already match proven ReachNodes!
                    std::vector<uint32_t> slot_rns(qc.body.size(), UINT32_MAX);
                    bool all_slots_reached = true;
                    for (size_t bi = 0; bi < qc.body.size(); ++bi) {
                        slot_rns[bi] = find_matching_reach(qc.body[bi].rel_id, qc.body[bi].args, *sat_lease);
                        if (slot_rns[bi] == UINT32_MAX) all_slots_reached = false;
                    }
                    if (all_slots_reached) {
                        sat_lease.release();
                        ChcCounterexample cex;
                        if (build_tree_cex_from_reach(qcid, slot_rns, cex)) {
                            res.status = LBool::UNSAT;
                            res.cex = std::move(cex);
                            return res;
                        }
                    } else if (qc.body.size() > 1) {
                        // Check joint Must-summary satisfiability across all body slots even if
                        // F[level]'s SAT model did not happen to pick the proven ReachNode tuple!
                        std::vector<uint32_t> joint_rns;
                        if (try_match_joint_reach(qc, nullptr, joint_rns, nullptr)) {
                            sat_lease.release();
                            ChcCounterexample cex;
                            if (build_tree_cex_from_reach(qcid, joint_rns, cex)) {
                                res.status = LBool::UNSAT;
                                res.cex = std::move(cex);
                                return res;
                            }
                        }
                    }

                    // Expand unreached slots first (then any remaining slot as fallback), releasing
                    // the clause solver lease BEFORE processing child POBs so the solver stays clean!
                    std::vector<size_t> try_order;
                    for (size_t bi = 0; bi < qc.body.size(); ++bi) {
                        if (slot_rns[bi] == UINT32_MAX) try_order.push_back(bi);
                    }
                    for (size_t bi = 0; bi < qc.body.size(); ++bi) {
                        if (slot_rns[bi] != UINT32_MAX) try_order.push_back(bi);
                    }
                    std::vector<std::pair<size_t, Term*>> slot_cubes;
                    slot_cubes.reserve(try_order.size());
                    if (sat_lease) {
                        for (size_t target_bi : try_order) {
                            Term* pc = project_predecessor_mbp(qc, target_bi, level, nullptr, *sat_lease, &slot_rns);
                            if (pc && pc != th_.false_term()) slot_cubes.emplace_back(target_bi, pc);
                        }
                        sat_lease.release();
                    }

                    bool query_handled = false;
                    for (const auto& [target_bi, pred_cube] : slot_cubes) {
                        size_t reach_before = reach_nodes_.size();
                        uint32_t lemmas_before = ground_learned_ + quant_learned_;
                        pobs_.clear();
                        uint32_t root_pob = add_pob(qc.body[target_bi].rel_id, level, 1,
                                                    pred_cube, UINT32_MAX, qcid, target_bi);
                        LBool br = process_pobs(level, root_pob, res);
                        if (br == LBool::UNSAT) {
                            return res; // Verified CEX populated in res!
                        }
                        if (br == LBool::SAT) {
                            if (pobs_[root_pob].reach_node != UINT32_MAX) {
                                // Root POB was proven reachable! Check if query is now jointly refutable.
                                std::vector<uint32_t> joint_rns;
                                if (try_match_joint_reach(qc, nullptr, joint_rns, nullptr)) {
                                    ChcCounterexample cex;
                                    if (build_tree_cex_from_reach(qcid, joint_rns, cex)) {
                                        res.status = LBool::UNSAT;
                                        res.cex = std::move(cex);
                                        return res;
                                    }
                                }
                                // If we learned a new ReachNode or lemma, try remaining slots / next iteration.
                                if (reach_nodes_.size() > reach_before ||
                                    (ground_learned_ + quant_learned_) > lemmas_before) {
                                    query_handled = true;
                                    break;
                                }
                                continue; // Try next slot in `slot_cubes`
                            }
                            query_handled = true;
                            break;
                        }
                    }
                    if (!query_handled) {
                        progress_ok = false;
                        break;
                    }
                }
                if (!progress_ok) {
                    res.reason_unknown = "pob-limit";
                    return res;
                }
                if (!any_query_sat) {
                    queries_blocked = true;
                    break;
                }
            }
            if (!queries_blocked) {
                res.reason_unknown = "pob-limit";
                return res;
            }

            // 2. Propagate lemmas from level k to k + 1 and check for inductive frame!
            uint32_t ind_lvl = propagate_and_find_inductive_level(level);
            if (ind_lvl != 0) {
                ChcSolution sol = build_solution_at_level(ind_lvl);
                std::string verr;
                if (!cfg_.verify_final ||
                    ChcVerifier::verify_solution(prob_, sol, verr, timeout_, cfg_.sat_solver)) {
                    res.status = LBool::SAT;
                    res.solution = std::move(sol);
                    res.ground_lemmas_learned = ground_learned_;
                    res.quant_lemmas_learned = quant_learned_;
                    return res;
                }
                // Verification rejected candidate (never return unsound SAT!).
                res.reason_unknown = "verify-failed: " + verr;
                return res;
            }
        }

        res.status = LBool::UNKNOWN;
        res.ground_lemmas_learned = ground_learned_;
        res.quant_lemmas_learned = quant_learned_;
        if (res.reason_unknown.empty()) res.reason_unknown = "max-level";
        return res;
    }

private:
    WorkerMode worker_mode() const noexcept {
        return pure_bv_ ? WorkerMode::NativeBv : WorkerMode::Standard;
    }

    bool is_cancelled() const {
        return timeout_ && timeout_->is_termination_requested();
    }

    Term* clause_constraint(const HornClause& c) const noexcept {
        return (c.id < simp_constraints_.size() && simp_constraints_[c.id])
                   ? simp_constraints_[c.id]
                   : c.constraint;
    }

    TermVariable* get_canonical_skvar(Sort* s, size_t slot) const {
        Sort* rs = s->real_sort();
        auto& vec = canon_skvars_[rs];
        while (vec.size() <= slot) {
            vec.push_back(th_.create_fresh_term_variable("qsk_" + std::to_string(vec.size()), rs));
        }
        return vec[slot];
    }

    TermVariable* get_canonical_qvar(Sort* s) {
        Sort* rs = s->real_sort();
        if (auto it = canon_qvars_.find(rs); it != canon_qvars_.end()) return it->second;
        TermVariable* qv = th_.create_term_variable("q", rs);
        canon_qvars_[rs] = qv;
        return qv;
    }

    std::pair<TermVariable*, TermVariable*> get_canonical_qvar_pair(Sort* s) {
        Sort* rs = s->real_sort();
        if (auto it = canon_qvar_pairs_.find(rs); it != canon_qvar_pairs_.end()) return it->second;
        TermVariable* q1 = th_.create_term_variable("q1", rs);
        TermVariable* q2 = th_.create_term_variable("q2", rs);
        canon_qvar_pairs_[rs] = {q1, q2};
        return {q1, q2};
    }

    // Collect ground instantiation candidates for `qv` (excluding patterns mentioning `other_qv`)
    // via strict array-scoped E-matching + affine select-pattern matching.
    void collect_affine_q_cands(QuantifiedFormula* q,
                                TermVariable* qv,
                                TermVariable* other_qv,
                                const std::vector<Term*>& ground_indices,
                                size_t max_cands,
                                std::vector<Term*>& out_cands,
                                const IndexPool* pool = nullptr) const {
        Sort* qs = qv->sort()->real_sort();
        TermSet seen_c;
        auto push_c = [&](Term* t) {
            if (!t || !t->sort()->real_sort()->equals_sort(qs)) return;
            if (out_cands.size() >= max_cands) return;
            if (seen_c.insert(t).second) out_cands.push_back(t);
        };

        std::vector<std::pair<Term*, Term*>> pats;
        collect_quant_select_idx_pats(q->subformula(), qv, pats);

        if (!pool) {
            for (Term* gi : ground_indices) push_c(gi);
        } else if (pats.empty()) {
            // Pure non-array quantifier: match against all known indices.
            for (Term* gi : pool->all) push_c(gi);
            return;
        }

        for (const auto& [pat_arr, pat] : pats) {
            if (other_qv && term_contains_var(pat, other_qv)) continue;
            auto get_src = [&]() -> const std::vector<Term*>* {
                if (!pool) return &ground_indices;
                if (!pat_arr->is_variable()) return &pool->all;
                auto it = pool->by_arr.find(pat_arr);
                if (it != pool->by_arr.end() && !it->second.empty()) return &it->second;
                return nullptr; // Array not touched in this clause/head -> no cross-array garbage!
            };
            const std::vector<Term*>* src = get_src();
            if (!src || src->empty()) continue;

            if (!qs->is_int_sort()) {
                if (pat == qv) {
                    for (Term* gi : *src) push_c(gi);
                }
                continue;
            }

            SMTAffineTerm paff = SMTAffineTerm::from_term(pat);
            Rational cq = Rational::zero();
            for (const auto& se : paff.summands()) {
                if (se.key == qv) { cq = se.value; break; }
            }
            if (cq.is_zero() || !cq.is_integral()) continue;
            bool nested = false;
            for (const auto& se : paff.summands()) {
                if (se.key != qv && term_contains_var(se.key, qv)) { nested = true; break; }
            }
            if (nested) continue;
            SMTAffineTerm rest = paff;
            rest.add(cq.negate(), qv);
            BigInt ci = cq.numerator();

            for (Term* gi : *src) {
                if (!gi->sort()->real_sort()->is_int_sort()) continue;
                SMTAffineTerm diff = SMTAffineTerm::from_term(gi);
                diff.add(Rational::mone(), rest);
                if (ci == BigInt(1)) {
                    push_c(simplify_chc_term(th_, diff.to_term(th_, th_.int_sort())));
                } else if (ci == BigInt(-1)) {
                    diff.negate();
                    push_c(simplify_chc_term(th_, diff.to_term(th_, th_.int_sort())));
                } else {
                    BigInt abs_c = ci.abs();
                    bool all_div = diff.constant().is_integral() &&
                                   BigInt::smt_mod(diff.constant().numerator(), abs_c).is_zero();
                    for (const auto& se : diff.summands()) {
                        if (!se.value.is_integral() ||
                            !BigInt::smt_mod(se.value.numerator(), abs_c).is_zero()) {
                            all_div = false;
                            break;
                        }
                    }
                    if (all_div) {
                        diff.mul(Rational::one().div(cq));
                        push_c(simplify_chc_term(th_, diff.to_term(th_, th_.int_sort())));
                    }
                }
            }
        }
    }

    bool add_lemma(uint32_t r, uint32_t lvl, Term* formula, bool is_quant) {
        if (r >= num_rels_ || lvl == 0 || !formula) return false;
        formula = simplify_chc_term(th_, formula);
        if (!formula || formula == th_.true_term() || term_has_leaked_aux_symbol(formula)) return false;

        // Verify purity: only canonical_params of `r` may appear free.
        const auto& cparams = prob_.rels[r].canonical_params;
        std::unordered_set<TermVariable*> allowed(cparams.begin(), cparams.end());
        for (TermVariable* fv : formula->free_vars()) {
            if (!allowed.count(fv)) return false;
        }

        auto& imap = lemma_idx_[r];
        if (auto it = imap.find(formula); it != imap.end()) {
            LemmaRec& rec = lemmas_[r][it->second];
            if (rec.max_level == INF_LEVEL || (lvl != INF_LEVEL && lvl <= rec.max_level)) {
                return false;
            }
            rec.max_level = lvl;
            ++global_epoch_;
            rel_epoch_[r] = global_epoch_;
            for (uint32_t succ : succ_rels_[r]) rel_epoch_[succ] = global_epoch_;
            return true;
        }
        if (is_quant) {
            uint32_t qcnt = 0;
            for (const auto& lr : lemmas_[r]) {
                if (lr.is_quant) ++qcnt;
            }
            if (qcnt >= cfg_.max_quant_lemmas_per_rel) return false;
            ++quant_learned_;
        } else {
            ++ground_learned_;
        }
        imap[formula] = lemmas_[r].size();
        lemmas_[r].push_back(LemmaRec{formula, lvl, is_quant});
        ++global_epoch_;
        rel_epoch_[r] = global_epoch_;
        for (uint32_t succ : succ_rels_[r]) rel_epoch_[succ] = global_epoch_;
        return true;
    }

    void collect_active_lemmas(uint32_t r,
                               uint32_t lvl,
                               std::vector<Term*>& out_ground,
                               std::vector<QuantifiedFormula*>& out_quant) const {
        if (lvl == 0) {
            out_ground.push_back(th_.false_term());
            return;
        }
        for (const LemmaRec& lr : lemmas_[r]) {
            if (lr.max_level == INF_LEVEL || lr.max_level >= lvl) {
                Term* sf = strip_annotations(lr.formula);
                if (lr.is_quant && sf->is_quantified() && sf->as_quant()->is_forall()) {
                    out_quant.push_back(sf->as_quant());
                } else {
                    out_ground.push_back(lr.formula);
                }
            }
        }
    }

    // Build sound ground instantiations of a positive 1-var or 2-var universal formula
    // using array-scoped `IndexPool` (or raw `ground_indices`) + affine select-pattern matching.
    void instantiate_quant_into(QuantifiedFormula* q,
                                const std::vector<Term*>& ground_indices,
                                std::vector<Term*>& out_insts,
                                TermSet& seen_inst,
                                const IndexPool* pool = nullptr) const {
        if (!q || !q->is_forall()) return;
        const size_t nv = q->variables().size();
        if (nv == 1) {
            TermVariable* qv = q->variables()[0];
            std::vector<Term*> cands;
            collect_affine_q_cands(q, qv, nullptr, ground_indices, cfg_.max_inst_per_quant, cands, pool);
            for (Term* cand : cands) {
                std::unordered_map<TermVariable*, Term*> sub{{qv, cand}};
                Term* inst = simplify_chc_term(th_, substitute_term(th_, q->subformula(), sub));
                if (inst && inst != th_.true_term() && seen_inst.insert(inst).second) {
                    out_insts.push_back(inst);
                }
            }
        } else if (nv == 2) {
            TermVariable* q0 = q->variables()[0];
            TermVariable* q1 = q->variables()[1];
            std::vector<Term*> c0, c1;
            const size_t side_cap = std::min<size_t>(12, cfg_.max_inst_per_quant);
            collect_affine_q_cands(q, q0, q1, ground_indices, side_cap, c0, pool);
            collect_affine_q_cands(q, q1, q0, ground_indices, side_cap, c1, pool);
            const size_t pair_cap = cfg_.max_inst_per_quant * 2;
            size_t emitted = 0;
            for (Term* a : c0) {
                for (Term* b : c1) {
                    if (emitted >= pair_cap) return;
                    std::unordered_map<TermVariable*, Term*> sub{{q0, a}, {q1, b}};
                    Term* inst = simplify_chc_term(th_, substitute_term(th_, q->subformula(), sub));
                    if (inst && inst != th_.true_term() && seen_inst.insert(inst).second) {
                        out_insts.push_back(inst);
                        ++emitted;
                    }
                }
            }
        }
    }

    // Check whether a ground quantifier instantiation is ACTUALLY violated in `worker`'s current SAT model.
    bool is_inst_violated_in_model(ChcWorkerSolver& worker, Term* inst) const {
        if (!inst || inst == th_.true_term()) return false;
        Term* s = strip_annotations(inst);
        if (s->is_application() && s->as_app()->function()->name() == smtlib::IMPLIES &&
            s->as_app()->num_params() == 2) {
            Term* gev = worker.eval(s->as_app()->param(0));
            if (gev == th_.false_term()) return false; // Vacuously satisfied!
            Term* pev = worker.eval(s->as_app()->param(1));
            return pev != th_.true_term();
        }
        Term* ev = worker.eval(inst);
        return ev != th_.true_term();
    }

    // Perform up to 3 TRUE MBQI refinement rounds on a SAT model of `worker`: ONLY assert
    // instantiations that are ACTUALLY VIOLATED in the current SAT model (avoiding spurious
    // Nelson-Oppen shared-term explosion on genuine SAT countermodels!).
    LBool refine_quant_sat_model(ChcWorkerSolver& worker,
                                 const std::vector<QuantifiedFormula*>& active_quants,
                                 const std::vector<Term*>& extra_ref_terms,
                                 const std::vector<Term*>& worker_assumps,
                                 TermSet& seen_inst) const {
        if (active_quants.empty()) return LBool::SAT;

        // Collect array variables referenced by active_quants so we can inspect model store keys.
        std::vector<Term*> q_arrays;
        TermSet seen_arr;
        for (QuantifiedFormula* q : active_quants) {
            TermSet vis;
            std::vector<Term*> stk{q->subformula()};
            while (!stk.empty()) {
                Term* t = strip_annotations(stk.back());
                stk.pop_back();
                if (!t || !vis.insert(t).second) continue;
                if (t->sort()->real_sort()->is_array_sort() && t->is_variable()) {
                    if (seen_arr.insert(t).second) q_arrays.push_back(t);
                }
                if (t->is_application()) {
                    for (Term* p : t->as_app()->parameters()) stk.push_back(p);
                }
            }
        }

        std::vector<Term*> all_known = extra_ref_terms;
        TermSet seen_known(all_known.begin(), all_known.end());
        LBool st = LBool::SAT;
        for (int round = 0; round < 3 && st == LBool::SAT; ++round) {
            if (is_cancelled()) return LBool::UNKNOWN;
            std::vector<Term*> model_indices;
            TermSet seen_mi;
            auto push_mi = [&](Term* t) {
                if (t && is_clean_ground_val(t)) {
                    if (seen_mi.insert(t).second) model_indices.push_back(t);
                    if (seen_known.insert(t).second) all_known.push_back(t);
                }
            };
            for (Term* rt : extra_ref_terms) {
                if (Term* ev = worker.eval(rt)) push_mi(ev);
            }
            for (Term* arr : q_arrays) {
                if (Term* av = worker.eval(arr)) {
                    std::vector<Term*> keys;
                    collect_store_keys_from_val(av, keys);
                    for (Term* k : keys) push_mi(k);
                }
            }

            std::vector<Term*> new_insts;
            constexpr size_t kMaxViolPerRound = 16;
            for (QuantifiedFormula* q : active_quants) {
                if (new_insts.size() >= kMaxViolPerRound) break;
                if (q->variables().size() == 1) {
                    TermVariable* qv = q->variables()[0];
                    std::vector<Term*> cands;
                    collect_affine_q_cands(q, qv, nullptr, (round == 0 ? all_known : model_indices), 16, cands);
                    for (Term* cand : cands) {
                        if (new_insts.size() >= kMaxViolPerRound) break;
                        std::unordered_map<TermVariable*, Term*> sub{{qv, cand}};
                        Term* inst = simplify_chc_term(th_, substitute_term(th_, q->subformula(), sub));
                        if (inst && inst != th_.true_term() && !seen_inst.count(inst) &&
                            is_inst_violated_in_model(worker, inst)) {
                            seen_inst.insert(inst);
                            new_insts.push_back(inst);
                        }
                    }
                } else if (q->variables().size() == 2) {
                    TermVariable* q0 = q->variables()[0];
                    TermVariable* q1 = q->variables()[1];
                    std::vector<Term*> mc0, mc1, ac0, ac1;
                    collect_affine_q_cands(q, q0, q1, model_indices, 8, mc0);
                    collect_affine_q_cands(q, q1, q0, model_indices, 8, mc1);
                    collect_affine_q_cands(q, q0, q1, all_known, 12, ac0);
                    collect_affine_q_cands(q, q1, q0, all_known, 12, ac1);
                    auto try_pair = [&](Term* a, Term* b) {
                        if (new_insts.size() >= kMaxViolPerRound) return;
                        std::unordered_map<TermVariable*, Term*> sub{{q0, a}, {q1, b}};
                        Term* inst = simplify_chc_term(th_, substitute_term(th_, q->subformula(), sub));
                        if (inst && inst != th_.true_term() && !seen_inst.count(inst) &&
                            is_inst_violated_in_model(worker, inst)) {
                            seen_inst.insert(inst);
                            new_insts.push_back(inst);
                        }
                    };
                    for (Term* a : mc0) for (Term* b : ac1) try_pair(a, b);
                    for (Term* a : ac0) for (Term* b : mc1) try_pair(a, b);
                }
            }
            if (new_insts.empty()) break;
            for (Term* ni : new_insts) worker.assert_formula(ni);
            st = worker_assumps.empty() ? worker.check_sat()
                                        : worker.check_sat_assuming_worker(worker_assumps);
        }
        return st;
    }

    // Lazily initialize / sync incremental persistent frame solver for `rel_id`.
    CachedFrameSolver& ensure_frame_solver(uint32_t rel_id) const {
        CachedFrameSolver& cfs = frame_solvers_[rel_id];
        if (!cfs.worker || cfs.queries >= 350) {
            cfs.worker = std::make_unique<ChcWorkerSolver>(th_, worker_mode(), 0, timeout_, cfg_.sat_solver);
            cfs.synced_lemmas = 0;
            cfs.lemma_acts.clear();
            cfs.queries = 0;
            cfs.always_unsat = false;
        }
        const auto& rlemmas = lemmas_[rel_id];
        Theory& wth = cfs.worker->worker_theory();
        while (cfs.synced_lemmas < rlemmas.size()) {
            size_t idx = cfs.synced_lemmas++;
            const LemmaRec& lr = rlemmas[idx];
            if (lr.is_quant) continue;
            if (lr.formula == th_.false_term()) {
                if (lr.max_level == INF_LEVEL) cfs.always_unsat = true;
                else {
                    FunctionSymbol* af = wth.get_or_create_fresh_aux_fun("@qf_act", {}, wth.bool_sort());
                    Term* act = wth.term(af);
                    cfs.worker->assert_worker_formula(wth.mk_not(act));
                    cfs.lemma_acts.emplace_back(idx, act);
                }
                continue;
            }
            std::vector<Term*> sz_ax;
            Term* one_f[1] = {lr.formula};
            ChcVerifier::collect_dt_size_axioms(th_, one_f, sz_ax);
            for (Term* ax : sz_ax) cfs.worker->assert_formula(ax);
            if (lr.max_level == INF_LEVEL) {
                cfs.worker->assert_formula(lr.formula);
            } else {
                FunctionSymbol* af = wth.get_or_create_fresh_aux_fun("@qf_act", {}, wth.bool_sort());
                Term* act = wth.term(af);
                Term* wf = cfs.worker->to_worker(lr.formula);
                cfs.worker->assert_worker_formula(wth.mk_implies(act, wf));
                cfs.lemma_acts.emplace_back(idx, act);
            }
        }
        return cfs;
    }

    // Lazily initialize / sync incremental persistent clause solver for `c`.
    CachedClauseSolver& ensure_clause_solver(const HornClause& c) const {
        CachedClauseSolver& ccs = clause_solvers_[c.id];
        if (!ccs.worker || ccs.queries >= 300) {
            ccs.worker = std::make_unique<ChcWorkerSolver>(th_, worker_mode(), 0, timeout_, cfg_.sat_solver);
            ccs.synced_body.assign(c.body.size(), 0);
            ccs.body_acts.assign(c.body.size(), {});
            ccs.queries = 0;
            ccs.always_unsat = false;
            ccs.checked_out = false;
            Term* cc = clause_constraint(c);
            if (cc && cc != th_.true_term()) {
                if (cc == th_.false_term()) {
                    ccs.always_unsat = true;
                } else {
                    ccs.worker->assert_formula(cc);
                    std::vector<Term*> sz_ax;
                    Term* one_f[1] = {cc};
                    ChcVerifier::collect_dt_size_axioms(th_, one_f, sz_ax);
                    for (Term* ax : sz_ax) ccs.worker->assert_formula(ax);
                }
            }
        }
        Theory& wth = ccs.worker->worker_theory();
        for (size_t bi = 0; bi < c.body.size(); ++bi) {
            const RelApp& b = c.body[bi];
            const auto& rlemmas = lemmas_[b.rel_id];
            const auto& bp = prob_.rels[b.rel_id].canonical_params;
            while (ccs.synced_body[bi] < rlemmas.size()) {
                size_t idx = ccs.synced_body[bi]++;
                const LemmaRec& lr = rlemmas[idx];
                if (lr.is_quant) continue;
                Term* sg = simplify_chc_term(th_, subst_rel_params(th_, bp, b.args, lr.formula));
                if (sg == th_.true_term()) continue;
                if (sg == th_.false_term()) {
                    if (lr.max_level == INF_LEVEL) {
                        ccs.always_unsat = true;
                    } else {
                        FunctionSymbol* af = wth.get_or_create_fresh_aux_fun("@qc_act", {}, wth.bool_sort());
                        Term* act = wth.term(af);
                        ccs.worker->assert_worker_formula(wth.mk_not(act));
                        ccs.body_acts[bi].emplace_back(idx, act);
                    }
                    continue;
                }
                std::vector<Term*> sz_ax;
                Term* one_f[1] = {sg};
                ChcVerifier::collect_dt_size_axioms(th_, one_f, sz_ax);
                for (Term* ax : sz_ax) ccs.worker->assert_formula(ax);
                if (lr.max_level == INF_LEVEL) {
                    ccs.worker->assert_formula(sg);
                } else {
                    FunctionSymbol* af = wth.get_or_create_fresh_aux_fun("@qc_act", {}, wth.bool_sort());
                    Term* act = wth.term(af);
                    Term* wsg = ccs.worker->to_worker(sg);
                    ccs.worker->assert_worker_formula(wth.mk_implies(act, wsg));
                    ccs.body_acts[bi].emplace_back(idx, act);
                }
            }
        }
        return ccs;
    }

    // Check if a ground `cube_lits` (over `c.head` params, or empty for query) is reachable
    // via clause `c` from body frame `body_lvl`, using cached persistent clause solvers!
    LBool check_clause_ground(const HornClause& c,
                              uint32_t body_lvl,
                              std::span<Term* const> cube_lits,
                              bool use_self_inductive,
                              std::vector<size_t>& out_core,
                              ActiveModelLease* out_sat_lease = nullptr) const {
        out_core.clear();
        if (out_sat_lease) out_sat_lease->release();
        if (body_lvl == 0 && !c.body.empty()) return LBool::UNSAT;

        std::vector<QuantifiedFormula*> active_quants;
        std::vector<Term*> self_neg_terms;
        Term* self_neg_lemma = (use_self_inductive && c.head.has_value() && !cube_lits.empty())
                                   ? negate_cube_to_lemma(th_, cube_lits)
                                   : nullptr;

        // Collect ground index terms & active body quantifiers (array-scoped for fast E-matching).
        Term* cc = clause_constraint(c);
        if (cc == th_.false_term()) return LBool::UNSAT;
        IndexPool idx_pool;
        if (cc && cc != th_.true_term()) {
            collect_index_pool(cc, idx_pool);
        }

        for (const RelApp& b : c.body) {
            std::vector<Term*> bg;
            std::vector<QuantifiedFormula*> bq;
            collect_active_lemmas(b.rel_id, body_lvl, bg, bq);
            const auto& bp = prob_.rels[b.rel_id].canonical_params;
            for (Term* g : bg) {
                Term* sg = simplify_chc_term(th_, subst_rel_params(th_, bp, b.args, g));
                if (sg == th_.false_term()) return LBool::UNSAT;
                if (sg != th_.true_term()) collect_index_pool(sg, idx_pool);
            }
            for (QuantifiedFormula* q : bq) {
                Term* sq = subst_rel_params(th_, bp, b.args, q);
                if (sq && sq->is_quantified() && sq->as_quant()->is_forall()) {
                    active_quants.push_back(sq->as_quant());
                }
            }
            if (self_neg_lemma && b.rel_id == c.head->rel_id) {
                Term* sn = simplify_chc_term(th_, subst_rel_params(th_, bp, b.args, self_neg_lemma));
                if (sn == th_.false_term()) return LBool::UNSAT;
                if (sn != th_.true_term()) {
                    self_neg_terms.push_back(sn);
                    collect_index_pool(sn, idx_pool);
                }
            }
        }

        // Substitute head cube literals
        std::vector<Term*> head_lits;
        head_lits.reserve(cube_lits.size());
        if (c.head.has_value()) {
            const auto& hp = prob_.rels[c.head->rel_id].canonical_params;
            for (size_t i = 0; i < cube_lits.size(); ++i) {
                Term* hl = simplify_chc_term(th_, subst_rel_params(th_, hp, c.head->args, cube_lits[i]));
                if (hl == th_.false_term()) {
                    out_core.push_back(i);
                    return LBool::UNSAT;
                }
                head_lits.push_back(hl);
                collect_index_pool(hl, idx_pool);
            }
        }
        sync_clause_array_aliases(c, idx_pool);

        std::vector<Term*> insts;
        TermSet seen_inst;
        for (QuantifiedFormula* q : active_quants) {
            instantiate_quant_into(q, idx_pool.all, insts, seen_inst, &idx_pool);
        }

        const bool use_cached = cfg_.use_incremental_solvers && !clause_solvers_[c.id].checked_out;
        CachedClauseSolver* ccs_ptr = nullptr;
        std::unique_ptr<ChcWorkerSolver> fresh_worker;
        ChcWorkerSolver* worker = nullptr;
        std::vector<Term*> w_assumps;

        if (use_cached) {
            ccs_ptr = &ensure_clause_solver(c);
            if (ccs_ptr->always_unsat) return LBool::UNSAT;
            worker = ccs_ptr->worker.get();
            ++ccs_ptr->queries;
            // Collect active body ground lemma activation literals for `body_lvl`
            for (size_t bi = 0; bi < c.body.size(); ++bi) {
                uint32_t br = c.body[bi].rel_id;
                for (const auto& [lidx, act] : ccs_ptr->body_acts[bi]) {
                    uint32_t ml = lemmas_[br][lidx].max_level;
                    if (ml == INF_LEVEL || ml >= body_lvl) w_assumps.push_back(act);
                }
            }
            worker->push(1);
        } else {
            fresh_worker = std::make_unique<ChcWorkerSolver>(th_, worker_mode(), 0, timeout_, cfg_.sat_solver);
            worker = fresh_worker.get();
            if (cc && cc != th_.true_term()) worker->assert_formula(cc);
            for (const RelApp& b : c.body) {
                std::vector<Term*> bg;
                std::vector<QuantifiedFormula*> unused_q;
                collect_active_lemmas(b.rel_id, body_lvl, bg, unused_q);
                const auto& bp = prob_.rels[b.rel_id].canonical_params;
                for (Term* g : bg) {
                    Term* sg = simplify_chc_term(th_, subst_rel_params(th_, bp, b.args, g));
                    if (sg != th_.true_term()) worker->assert_formula(sg);
                }
            }
        }

        for (Term* sn : self_neg_terms) worker->assert_formula(sn);
        for (Term* inst : insts) worker->assert_formula(inst);

        std::vector<Term*> temp_for_size = self_neg_terms;
        for (Term* hl : head_lits) temp_for_size.push_back(hl);
        if (!use_cached && cc) temp_for_size.push_back(cc);
        std::vector<Term*> size_axioms;
        ChcVerifier::collect_dt_size_axioms(th_, temp_for_size, size_axioms);
        for (Term* ax : size_axioms) worker->assert_formula(ax);

        // Guard each head cube literal with an activation literal for UNSAT core extraction!
        std::unordered_map<Term*, size_t, TermPtrHash, TermPtrEq> act_to_idx;
        Theory& wth = worker->worker_theory();
        for (size_t i = 0; i < head_lits.size(); ++i) {
            if (head_lits[i] == th_.true_term()) continue;
            FunctionSymbol* af = wth.get_or_create_fresh_aux_fun("@qa_act", {}, wth.bool_sort());
            Term* act = wth.term(af);
            Term* whl = worker->to_worker(head_lits[i]);
            worker->assert_worker_formula(wth.mk_implies(act, whl));
            w_assumps.push_back(act);
            act_to_idx[act] = i;
        }

        LBool st = w_assumps.empty() ? worker->check_sat() : worker->check_sat_assuming_worker(w_assumps);
        if (st == LBool::SAT && !active_quants.empty()) {
            st = refine_quant_sat_model(*worker, active_quants, idx_pool.all, w_assumps, seen_inst);
        }

        if (st == LBool::UNSAT) {
            if (!act_to_idx.empty()) {
                for (Term* ua : worker->get_unsat_assumptions_worker()) {
                    if (auto it = act_to_idx.find(ua); it != act_to_idx.end()) {
                        out_core.push_back(it->second);
                    }
                }
                std::sort(out_core.begin(), out_core.end());
                out_core.erase(std::unique(out_core.begin(), out_core.end()), out_core.end());
            }
            if (use_cached) worker->pop(1);
            return LBool::UNSAT;
        }
        if (st == LBool::SAT && out_sat_lease) {
            if (use_cached) {
                ccs_ptr->checked_out = true;
                out_sat_lease->worker = worker;
                out_sat_lease->owner = ccs_ptr;
                out_sat_lease->owns_standalone = false;
            } else {
                out_sat_lease->worker = fresh_worker.get();
                out_sat_lease->owner = nullptr;
                out_sat_lease->owns_standalone = true;
                out_sat_lease->standalone = std::move(fresh_worker);
            }
            return LBool::SAT;
        }
        if (use_cached) {
            worker->pop(1);
            if (st == LBool::UNKNOWN) ccs_ptr->worker.reset();
        }
        return st;
    }

    // Check if candidate quantified lemma `cand_q` (over `prob_.rels[rel_id].canonical_params`)
    // is satisfied by clause `c` from body frame `body_lvl` (with optional self-inductiveness),
    // reusing cached persistent clause solvers!
    LBool check_clause_quant(const HornClause& c,
                             uint32_t body_lvl,
                             QuantifiedFormula* cand_q,
                             bool use_self_inductive) const {
        if (!cand_q || !cand_q->is_forall() || !c.head.has_value()) return LBool::UNKNOWN;
        if (body_lvl == 0 && !c.body.empty()) return LBool::UNSAT;

        const uint32_t hrel = c.head->rel_id;
        const auto& hp = prob_.rels[hrel].canonical_params;

        // Skolemize negated head universal quantifier: not (forall q. psi(q)) <=> not psi(sk_q)
        Term* h_inst = subst_rel_params(th_, hp, c.head->args, cand_q);
        if (!h_inst || !h_inst->is_quantified() || !h_inst->as_quant()->is_forall()) {
            return LBool::UNKNOWN;
        }
        auto* hq = h_inst->as_quant();
        Term* cc = clause_constraint(c);
        if (cc == th_.false_term()) return LBool::UNSAT;
        std::vector<Term*> sk_vars;
        std::unordered_map<TermVariable*, Term*> sk_sub;
        for (size_t qi = 0; qi < hq->variables().size(); ++qi) {
            TermVariable* qv = hq->variables()[qi];
            TermVariable* sk = get_canonical_skvar(qv->sort(), qi);
            sk_sub[qv] = sk;
            sk_vars.push_back(sk);
        }
        Term* neg_head = simplify_chc_term(th_, th_.mk_not(substitute_term(th_, hq->subformula(), sk_sub)));
        if (neg_head == th_.false_term()) return LBool::UNSAT;

        std::vector<QuantifiedFormula*> active_quants;
        IndexPool idx_pool;
        for (Term* sk : sk_vars) idx_pool.add_global(sk);
        if (cc && cc != th_.true_term()) {
            collect_index_pool(cc, idx_pool);
        }
        collect_index_pool(neg_head, idx_pool);

        for (const RelApp& b : c.body) {
            std::vector<Term*> bg;
            std::vector<QuantifiedFormula*> bq;
            collect_active_lemmas(b.rel_id, body_lvl, bg, bq);
            const auto& bp = prob_.rels[b.rel_id].canonical_params;
            for (Term* g : bg) {
                Term* sg = simplify_chc_term(th_, subst_rel_params(th_, bp, b.args, g));
                if (sg == th_.false_term()) return LBool::UNSAT;
                if (sg != th_.true_term()) collect_index_pool(sg, idx_pool);
            }
            for (QuantifiedFormula* q : bq) {
                Term* sq = subst_rel_params(th_, bp, b.args, q);
                if (sq && sq->is_quantified() && sq->as_quant()->is_forall()) {
                    active_quants.push_back(sq->as_quant());
                }
            }
            if (use_self_inductive && b.rel_id == hrel) {
                Term* sq = subst_rel_params(th_, bp, b.args, cand_q);
                if (sq && sq->is_quantified() && sq->as_quant()->is_forall()) {
                    active_quants.push_back(sq->as_quant());
                }
            }
        }
        sync_clause_array_aliases(c, idx_pool);

        std::vector<Term*> insts;
        TermSet seen_inst;
        for (QuantifiedFormula* q : active_quants) {
            instantiate_quant_into(q, idx_pool.all, insts, seen_inst, &idx_pool);
        }
        // Bounded 1-hop E-matching saturation for transitive array relations (`a3 -> a2 -> a1`)
        if (!insts.empty() && insts.size() <= 24) {
            size_t prev_inst_sz = insts.size();
            for (size_t k = 0; k < prev_inst_sz; ++k) collect_index_pool(insts[k], idx_pool);
            idx_pool.propagate_aliases();
            for (QuantifiedFormula* q : active_quants) {
                if (insts.size() >= 48) break;
                instantiate_quant_into(q, idx_pool.all, insts, seen_inst, &idx_pool);
            }
        }

        const bool use_cached = cfg_.use_incremental_solvers && !clause_solvers_[c.id].checked_out;
        CachedClauseSolver* ccs_ptr = nullptr;
        std::unique_ptr<ChcWorkerSolver> fresh_worker;
        ChcWorkerSolver* worker = nullptr;
        std::vector<Term*> w_assumps;

        if (use_cached) {
            ccs_ptr = &ensure_clause_solver(c);
            if (ccs_ptr->always_unsat) return LBool::UNSAT;
            worker = ccs_ptr->worker.get();
            ++ccs_ptr->queries;
            // Pre-skolemize canonical Skolem variables at stack level 0 before push(1)!
            for (Term* sk : sk_vars) (void)worker->to_worker(sk);
            for (size_t bi = 0; bi < c.body.size(); ++bi) {
                uint32_t br = c.body[bi].rel_id;
                for (const auto& [lidx, act] : ccs_ptr->body_acts[bi]) {
                    uint32_t ml = lemmas_[br][lidx].max_level;
                    if (ml == INF_LEVEL || ml >= body_lvl) w_assumps.push_back(act);
                }
            }
            worker->push(1);
        } else {
            fresh_worker = std::make_unique<ChcWorkerSolver>(th_, worker_mode(), 0, timeout_, cfg_.sat_solver);
            worker = fresh_worker.get();
            if (cc && cc != th_.true_term()) worker->assert_formula(cc);
            for (const RelApp& b : c.body) {
                std::vector<Term*> bg;
                std::vector<QuantifiedFormula*> unused_q;
                collect_active_lemmas(b.rel_id, body_lvl, bg, unused_q);
                const auto& bp = prob_.rels[b.rel_id].canonical_params;
                for (Term* g : bg) {
                    Term* sg = simplify_chc_term(th_, subst_rel_params(th_, bp, b.args, g));
                    if (sg != th_.true_term()) worker->assert_formula(sg);
                }
            }
        }

        worker->assert_formula(neg_head);
        for (Term* inst : insts) worker->assert_formula(inst);

        std::vector<Term*> sz_in{neg_head};
        if (!use_cached && cc) sz_in.push_back(cc);
        std::vector<Term*> size_axioms;
        ChcVerifier::collect_dt_size_axioms(th_, sz_in, size_axioms);
        for (Term* ax : size_axioms) worker->assert_formula(ax);

        LBool st = w_assumps.empty() ? worker->check_sat() : worker->check_sat_assuming_worker(w_assumps);
        if (st == LBool::SAT && !active_quants.empty()) {
            st = refine_quant_sat_model(*worker, active_quants, idx_pool.all, w_assumps, seen_inst);
        }
        if (use_cached) {
            worker->pop(1);
            if (st == LBool::UNKNOWN) ccs_ptr->worker.reset();
        }
        return st;
    }

    // Check if `cand_q` holds on ALL defining clauses of `rel_id` at `body_lvl`.
    // If it fails ONLY on incoming clauses from other relations (not facts, not self-loops),
    // records those failing incoming clause IDs in `out_failed_incoming`.
    bool verify_quant_candidate(uint32_t rel_id,
                                uint32_t body_lvl,
                                QuantifiedFormula* cand_q,
                                std::vector<uint32_t>* out_failed_incoming = nullptr) const {
        if (out_failed_incoming) out_failed_incoming->clear();
        bool failed_non_incoming = false;
        // 1. Check fact clauses first (cheapest filter!)
        for (uint32_t cid : head_clauses_[rel_id]) {
            const HornClause& c = prob_.clauses[cid];
            if (!c.is_fact()) continue;
            if (check_clause_quant(c, 0, cand_q, false) != LBool::UNSAT) {
                return false;
            }
        }
        if (body_lvl == 0) return true;
        // 2. Check self-loop clauses next (with self-inductive hypothesis!)
        for (uint32_t cid : head_clauses_[rel_id]) {
            const HornClause& c = prob_.clauses[cid];
            if (c.is_fact()) continue;
            bool is_self = (c.body.size() == 1 && c.body[0].rel_id == rel_id);
            if (!is_self) continue;
            if (check_clause_quant(c, body_lvl, cand_q, true) != LBool::UNSAT) {
                return false;
            }
        }
        // 3. Check incoming inter-relation (or multi-body) clauses
        for (uint32_t cid : head_clauses_[rel_id]) {
            const HornClause& c = prob_.clauses[cid];
            if (c.is_fact()) continue;
            bool is_self = (c.body.size() == 1 && c.body[0].rel_id == rel_id);
            if (is_self) continue;
            if (check_clause_quant(c, body_lvl, cand_q, true) != LBool::UNSAT) {
                if (c.body.size() == 1 && out_failed_incoming) {
                    out_failed_incoming->push_back(cid);
                } else {
                    failed_non_incoming = true;
                    break;
                }
            }
        }
        if (failed_non_incoming) return false;
        return !out_failed_incoming || out_failed_incoming->empty();
    }

    // Check if `cube_lits` is blocked in frame `F[lvl](rel_id)` directly using cached frame solver!
    bool is_cube_blocked_in_frame(uint32_t rel_id,
                                  uint32_t lvl,
                                  std::span<Term* const> cube_lits) const {
        if (lvl == 0) return false;
        std::vector<Term*> bg;
        std::vector<QuantifiedFormula*> bq;
        collect_active_lemmas(rel_id, lvl, bg, bq);
        if (bg.empty() && bq.empty()) return false;

        IndexPool idx_pool;
        for (Term* g : bg) collect_index_pool(g, idx_pool);
        for (Term* l : cube_lits) collect_index_pool(l, idx_pool);
        idx_pool.propagate_aliases();

        std::vector<Term*> insts;
        TermSet seen_inst;
        for (QuantifiedFormula* q : bq) instantiate_quant_into(q, idx_pool.all, insts, seen_inst, &idx_pool);

        if (cfg_.use_incremental_solvers) {
            CachedFrameSolver& cfs = ensure_frame_solver(rel_id);
            if (cfs.always_unsat) return true;
            ++cfs.queries;
            std::vector<Term*> w_assumps;
            for (const auto& [lidx, act] : cfs.lemma_acts) {
                uint32_t ml = lemmas_[rel_id][lidx].max_level;
                if (ml == INF_LEVEL || ml >= lvl) w_assumps.push_back(act);
            }
            cfs.worker->push(1);
            for (Term* l : cube_lits) cfs.worker->assert_formula(l);
            for (Term* inst : insts) cfs.worker->assert_formula(inst);
            std::vector<Term*> sz_ax;
            ChcVerifier::collect_dt_size_axioms(th_, cube_lits, sz_ax);
            for (Term* ax : sz_ax) cfs.worker->assert_formula(ax);

            LBool st = w_assumps.empty() ? cfs.worker->check_sat()
                                         : cfs.worker->check_sat_assuming_worker(w_assumps);
            if (st == LBool::SAT && !bq.empty()) {
                st = refine_quant_sat_model(*cfs.worker, bq, idx_pool.all, w_assumps, seen_inst);
            }
            cfs.worker->pop(1);
            if (st == LBool::UNKNOWN) cfs.worker.reset();
            return st == LBool::UNSAT;
        }

        ChcWorkerSolver worker(th_, worker_mode(), 0, timeout_, cfg_.sat_solver);
        for (Term* g : bg) worker.assert_formula(g);
        for (Term* l : cube_lits) worker.assert_formula(l);
        for (Term* inst : insts) worker.assert_formula(inst);

        LBool st = worker.check_sat();
        if (st == LBool::SAT && !bq.empty()) {
            st = refine_quant_sat_model(worker, bq, idx_pool.all, {}, seen_inst);
        }
        return st == LBool::UNSAT;
    }

    // Check if ALL defining clauses of `rel_id` fail to reach `cube_lits` at `body_lvl`.
    LBool check_rel_transition(uint32_t rel_id,
                               uint32_t body_lvl,
                               std::span<Term* const> cube_lits,
                               bool use_self_inductive,
                               std::vector<size_t>& out_union_core,
                               uint32_t& out_sat_cid,
                               ActiveModelLease* out_sat_lease = nullptr) const {
        out_union_core.clear();
        out_sat_cid = UINT32_MAX;
        if (out_sat_lease) out_sat_lease->release();
        std::unordered_set<size_t> core_set;

        // Check facts first so base reachability / fact-blocking is discovered immediately.
        for (int pass = 0; pass < 2; ++pass) {
            for (uint32_t cid : head_clauses_[rel_id]) {
                const HornClause& c = prob_.clauses[cid];
                if ((pass == 0) != c.is_fact()) continue;
                if (body_lvl == 0 && !c.is_fact()) continue;
                std::vector<size_t> c_core;
                ActiveModelLease lease;
                LBool st = check_clause_ground(c, body_lvl, cube_lits, use_self_inductive, c_core,
                                               out_sat_lease ? &lease : nullptr);
                if (st == LBool::SAT) {
                    out_sat_cid = cid;
                    if (out_sat_lease) *out_sat_lease = std::move(lease);
                    return LBool::SAT;
                }
                if (st == LBool::UNKNOWN) return LBool::UNKNOWN;
                for (size_t idx : c_core) core_set.insert(idx);
            }
        }
        out_union_core.assign(core_set.begin(), core_set.end());
        std::sort(out_union_core.begin(), out_union_core.end());
        return LBool::UNSAT;
    }

    // Project a predecessor cube for body slot `target_bi` of clause `c` from an active SAT model
    // using Multi-Theory MBP (`helix::mbp::generalize_model`), using tight Must-summary ReachNodes
    // for already-reached sibling slots in nonlinear clauses!
    Term* project_predecessor_mbp(const HornClause& c,
                                  size_t target_bi,
                                  uint32_t body_lvl,
                                  Term* head_cube,
                                  ChcWorkerSolver& sat_worker,
                                  const std::vector<uint32_t>* slot_reach_ids = nullptr) const {
        const RelApp& tb = c.body[target_bi];
        const auto& bparams = prob_.rels[tb.rel_id].canonical_params;
        if (bparams.empty()) return th_.true_term();

        std::vector<Term*> pforms;
        Term* cc = clause_constraint(c);
        if (cc && cc != th_.true_term()) {
            pforms.push_back(cc);
        }
        if (head_cube && head_cube != th_.true_term() && c.head.has_value()) {
            const auto& hp = prob_.rels[c.head->rel_id].canonical_params;
            pforms.push_back(subst_rel_params(th_, hp, c.head->args, head_cube));
        }

        // Constrain sibling body slots in nonlinear clauses using ReachNode Must-summaries
        // (when available) or active ground frame lemmas!
        for (size_t j = 0; j < c.body.size(); ++j) {
            if (j == target_bi) continue;
            const auto& jp = prob_.rels[c.body[j].rel_id].canonical_params;
            if (slot_reach_ids && j < slot_reach_ids->size() && (*slot_reach_ids)[j] != UINT32_MAX) {
                Term* rc = reach_nodes_[(*slot_reach_ids)[j]].fact_cube;
                if (rc && rc != th_.true_term()) {
                    pforms.push_back(subst_rel_params(th_, jp, c.body[j].args, rc));
                    continue;
                }
            }
            if (body_lvl == 0) continue;
            std::vector<Term*> bg;
            std::vector<QuantifiedFormula*> bq;
            collect_active_lemmas(c.body[j].rel_id, body_lvl, bg, bq);
            for (Term* g : bg) {
                pforms.push_back(subst_rel_params(th_, jp, c.body[j].args, g));
            }
        }

        // Bind target body canonical params to `tb.args`
        std::unordered_map<TermVariable*, Term*> bparam_to_arg;
        for (size_t i = 0; i < bparams.size() && i < tb.args.size(); ++i) {
            pforms.push_back(th_.mk_eq(bparams[i], tb.args[i]));
            bparam_to_arg[bparams[i]] = tb.args[i];
        }

        std::unordered_set<TermVariable*> keep_set(bparams.begin(), bparams.end());
        std::unordered_set<TermVariable*> elim_seen;
        std::vector<Term*> elim_terms;
        for (Term* pf : pforms) {
            for (TermVariable* fv : pf->free_vars()) {
                if (!keep_set.count(fv) && elim_seen.insert(fv).second) elim_terms.push_back(fv);
            }
        }

        // Evaluator backed by `sat_worker`'s active SAT model (mapping `bparams[i]` -> `tb.args[i]`).
        mbp::EvalFn eval_fn = [&](Term* t) -> Term* {
            if (!t) return th_.false_term();
            Term* mapped = substitute_term(th_, t, bparam_to_arg);
            Term* ev = sat_worker.eval(mapped);
            return ev ? ev : mapped;
        };

        try {
            Term* proj = mbp::generalize_model(th_, eval_fn, pforms, elim_terms,
                                               mbp::GenMode::PROJ_LOCAL, 8);
            if (proj && proj != th_.false_term()) {
                bool pure = !term_has_leaked_aux_symbol(proj);
                if (pure) {
                    for (TermVariable* fv : proj->free_vars()) {
                        if (!keep_set.count(fv)) { pure = false; break; }
                    }
                }
                if (pure) {
                    Term* simp = simplify_chc_term(th_, proj);
                    if (simp && simp != th_.false_term()) {
                        return simp;
                    }
                }
            }
        } catch (const std::exception&) {
            // Fall through to model-value cube fallback
        }

        // Sound concrete fallback cube over `bparams` (never leaking aux symbols).
        std::vector<Term*> eqs;
        for (size_t i = 0; i < bparams.size() && i < tb.args.size(); ++i) {
            Term* mv = sat_worker.eval(tb.args[i]);
            if (!mv || !is_clean_ground_val(mv)) continue;
            if (bparams[i]->sort()->is_bool_sort()) {
                eqs.push_back(mv == th_.true_term() ? static_cast<Term*>(bparams[i])
                                                    : th_.mk_not(bparams[i]));
            } else if (!bparams[i]->sort()->real_sort()->is_array_sort()) {
                eqs.push_back(th_.mk_eq(bparams[i], mv));
            } else {
                // For array params, emit store-key select equalities rather than raw const-array eqs
                std::vector<Term*> keys;
                collect_store_keys_from_val(mv, keys);
                auto* sel_f = th_.get_select_fun(bparams[i]->sort());
                for (Term* k : keys) {
                    Term* sel_val = sat_worker.eval(th_.term(sel_f, tb.args[i], k));
                    if (sel_val && is_clean_ground_val(sel_val)) {
                        eqs.push_back(th_.mk_eq(th_.term(sel_f, bparams[i], k), sel_val));
                    }
                }
            }
        }
        return simplify_chc_term(th_, mk_conj(th_, eqs));
    }

    // Seed cheap verified inductive ground bounds (p >= 0, p > 0, ctr <= bnd, mod(ctr, step) = 0) at INF_LEVEL.
    void seed_inductive_scalar_bounds() {
        Sort* is = th_.int_sort();
        Sort* i2[2] = {is, is};
        FunctionSymbol* geq_f = th_.get_function(smtlib::GEQ, i2);
        FunctionSymbol* gt_f = th_.get_function(smtlib::GT, i2);
        FunctionSymbol* leq_f = th_.get_function(smtlib::LEQ, i2);
        FunctionSymbol* mod_f = th_.get_function(smtlib::MOD, i2);
        Term* zero = th_.numeral(0, is);

        // Fixpoint topological passes handle multi-phase chains (e.g. copy1..9, init2..9)
        for (int pass = 0; pass < 16; ++pass) {
            bool any_added = false;
            for (uint32_t r = 0; r < num_rels_; ++r) {
                if (is_cancelled()) return;
                const auto& meta = metas_[r];
                if (meta.int_params.empty() || head_clauses_[r].empty()) continue;
                const auto& params = prob_.rels[r].canonical_params;

                std::vector<Term*> cands;
                for (uint32_t pi : meta.int_params) {
                    cands.push_back(th_.term(gt_f, params[pi], zero));
                    cands.push_back(th_.term(geq_f, params[pi], zero));
                }
                for (TermVariable* ctr : meta.counters) {
                    for (Term* bnd : meta.bounds) {
                        if (static_cast<Term*>(ctr) != bnd) cands.push_back(th_.term(leq_f, ctr, bnd));
                    }
                    // Lower-bound scalar invariants `p <= ctr` for loops starting at an Int param `p`
                    for (uint32_t pi : meta.int_params) {
                        TermVariable* pv = params[pi];
                        if (pv == ctr) continue;
                        if (std::find(meta.base_ptrs.begin(), meta.base_ptrs.end(), pv) != meta.base_ptrs.end()) {
                            continue;
                        }
                        cands.push_back(th_.term(leq_f, pv, ctr));
                    }
                }
                for (const auto& [ctr, st] : meta.counter_steps) {
                    if (st > 1) {
                        cands.push_back(th_.mk_eq(th_.term(mod_f, ctr, th_.numeral(st, is)), zero));
                    }
                }

                for (Term* cand : cands) {
                    if (is_cancelled()) return;
                    if (lemma_idx_[r].count(cand)) continue;
                    auto fit = failed_ground_epoch_[r].find(cand);
                    if (fit != failed_ground_epoch_[r].end() && fit->second == rel_epoch_[r]) continue;
                    std::vector<Term*> neg_cube;
                    negate_lemma_to_cube(th_, cand, neg_cube);
                    std::vector<size_t> core;
                    uint32_t sat_cid = UINT32_MAX;
                    if (check_rel_transition(r, INF_LEVEL, neg_cube, true, core, sat_cid) == LBool::UNSAT) {
                        if (add_lemma(r, INF_LEVEL, cand, false)) any_added = true;
                    } else {
                        failed_ground_epoch_[r][cand] = rel_epoch_[r];
                    }
                }
            }
            if (!any_added) break;
        }
    }

    // Seed verified INF_LEVEL quantified invariants from self-loop `store` write patterns
    // (single-array writes, multi-array simultaneous writes, multi-select transitive composition,
    //  and tail-split forwarding for in-place modification loops).
    void seed_loop_write_quant_invariants() {
        Sort* is = th_.int_sort();
        Sort* i2[2] = {is, is};
        FunctionSymbol* leq_f = th_.get_function(smtlib::LEQ, i2);
        FunctionSymbol* lt_f = th_.get_function(smtlib::LT, i2);
        FunctionSymbol* plus_f = th_.get_function(smtlib::PLUS, i2);
        FunctionSymbol* minus_f = th_.get_function(smtlib::MINUS, i2);
        FunctionSymbol* mod_f = th_.get_function(smtlib::MOD, i2);
        Term* zero = th_.numeral(0, is);
        TermVariable* qv = get_canonical_qvar(is);
        std::array<TermVariable*, 1> qarr{qv};

        auto verify_inf_cached = [&](uint32_t r, QuantifiedFormula* qf) -> bool {
            if (!qf || lemma_idx_[r].count(qf)) return false;
            auto it = failed_quant_epoch_[r].find(qf);
            if (it != failed_quant_epoch_[r].end() && it->second == rel_epoch_[r]) return false;
            if (verify_quant_candidate(r, INF_LEVEL, qf)) return true;
            failed_quant_epoch_[r][qf] = rel_epoch_[r];
            return false;
        };

        auto canon_select_indices = [&](Term* root) -> Term* {
            return transform_term(th_, root, [&](Term* st) -> Term* {
                if (st && st->is_application() &&
                    st->as_app()->function()->name() == smtlib::SELECT &&
                    st->as_app()->num_params() == 2 &&
                    st->as_app()->param(1)->sort()->real_sort()->is_int_sort()) {
                    Term* cidx = simplify_chc_term(
                        th_, SMTAffineTerm::from_term(st->as_app()->param(1)).to_term(th_, is));
                    if (cidx != st->as_app()->param(1)) {
                        return th_.term(st->as_app()->function(), st->as_app()->param(0), cidx);
                    }
                }
                return st;
            });
        };

        auto try_seed_quant = [&](uint32_t r, Term* guard, Term* body_q) -> bool {
            if (is_cancelled() || !body_q || !term_contains_var(body_q, qv)) return false;
            const auto& cparams = prob_.rels[r].canonical_params;
            std::unordered_set<TermVariable*> allowed(cparams.begin(), cparams.end());
            allowed.insert(qv);
            Term* inner = (guard && guard != th_.true_term()) ? th_.mk_implies(guard, body_q) : body_q;
            inner = simplify_chc_term(th_, inner);
            if (!inner || inner == th_.true_term() || !term_contains_var(inner, qv)) return false;
            for (TermVariable* fv : inner->free_vars()) {
                if (!allowed.count(fv)) return false;
            }
            QuantifiedFormula* qf = th_.forall(qarr, inner);
            if (verify_inf_cached(r, qf)) {
                return add_lemma(r, INF_LEVEL, qf, true);
            }
            return false;
        };

        auto extract_base_for_ctr = [&](Term* idx_c, TermVariable* ctr, Term*& out_ctr_expr) -> Term* {
            SMTAffineTerm aff = SMTAffineTerm::from_term(idx_c);
            Rational cc = Rational::zero();
            for (const auto& se : aff.summands()) {
                if (se.key == ctr) { cc = se.value; break; }
            }
            if (!(cc == Rational::one())) return nullptr;
            SMTAffineTerm base_aff = aff;
            base_aff.add(Rational::mone(), ctr);
            Term* base_t = simplify_chc_term(th_, base_aff.to_term(th_, is));
            out_ctr_expr = simplify_chc_term(th_, th_.term(minus_f, qv, base_t));
            return base_t;
        };

        // Helper: narrow a 1-var interval guard `(<= lo q) /\ (< q hi)` to the unwritten tail
        // `(<= (+ lo ctr) q) /\ (< q hi)` for in-place modification loops!
        auto try_narrow_to_tail = [&](QuantifiedFormula* mq, TermVariable* ctr) -> QuantifiedFormula* {
            if (!mq || !mq->is_forall() || mq->variables().size() != 1) return nullptr;
            TermVariable* lqv = mq->variables()[0];
            Term* sub = strip_annotations(mq->subformula());
            if (!sub->is_application() || sub->as_app()->function()->name() != smtlib::IMPLIES ||
                sub->as_app()->num_params() != 2) {
                return nullptr;
            }
            std::vector<Term*> g_lits;
            flatten_conjunction(sub->as_app()->param(0), g_lits);
            Term* body = sub->as_app()->param(1);
            bool modified = false;
            for (Term*& gl : g_lits) {
                Term* sgl = strip_annotations(gl);
                if (!sgl->is_application() || sgl->as_app()->num_params() != 2) continue;
                auto* ga = sgl->as_app();
                std::string_view nm = ga->function()->name();
                if (nm == smtlib::LEQ && strip_annotations(ga->param(1)) == lqv) {
                    Term* lo = strip_annotations(ga->param(0));
                    if (!term_contains_var(lo, ctr)) {
                        gl = simplify_chc_term(th_, th_.term(leq_f, th_.term(plus_f, lo, ctr), lqv));
                        modified = true;
                    }
                } else if (nm == smtlib::GEQ && strip_annotations(ga->param(0)) == lqv) {
                    Term* lo = strip_annotations(ga->param(1));
                    if (!term_contains_var(lo, ctr)) {
                        gl = simplify_chc_term(th_, th_.term(leq_f, th_.term(plus_f, lo, ctr), lqv));
                        modified = true;
                    }
                }
            }
            if (!modified) return nullptr;
            Term* inner = simplify_chc_term(th_, th_.mk_implies(mk_conj(th_, g_lits), body));
            return th_.forall(mq->variables(), inner);
        };

        // Forward-propagate verified INF_LEVEL quantified lemmas across `prev_rel -> next_rel` clauses
        // (including tail-split narrowing for in-place array update loops!).
        auto forward_propagate = [&]() -> bool {
            bool any_added = false;
            for (uint32_t next_r = 0; next_r < num_rels_; ++next_r) {
                if (is_cancelled()) return any_added;
                const auto& meta_n = metas_[next_r];
                if (meta_n.arr_params.empty() || meta_n.incoming_maps.empty()) continue;
                const auto& nparams = prob_.rels[next_r].canonical_params;
                std::unordered_set<TermVariable*> nallowed(nparams.begin(), nparams.end());
                nallowed.insert(qv);

                for (const auto& imap : meta_n.incoming_maps) {
                    uint32_t prev_r = imap.body_rel;
                    std::unordered_map<TermVariable*, Term*> prev_to_next;
                    for (const auto& [hp, bp_expr] : imap.head_to_body_arg) {
                        if (bp_expr && bp_expr->is_variable()) {
                            prev_to_next[bp_expr->as_var()] = hp;
                        }
                    }

                    std::vector<QuantifiedFormula*> prev_qs;
                    for (const LemmaRec& lr : lemmas_[prev_r]) {
                        if (lr.is_quant && lr.max_level == INF_LEVEL &&
                            strip_annotations(lr.formula)->is_quantified()) {
                            prev_qs.push_back(strip_annotations(lr.formula)->as_quant());
                        }
                    }

                    for (QuantifiedFormula* pq : prev_qs) {
                        if (is_cancelled()) return any_added;
                        std::vector<Term*> transformed;
                        for (const auto& [ctr, bnd] : imap.exit_bound_pairs) {
                            if (term_contains_var(pq, ctr)) {
                                // Ensure `bnd` maps cleanly into `next_r` (free vars in prev_to_next)
                                bool bnd_ok = true;
                                for (TermVariable* fv : bnd->free_vars()) {
                                    if (!prev_to_next.count(fv)) { bnd_ok = false; break; }
                                }
                                if (bnd_ok) {
                                    std::unordered_map<TermVariable*, Term*> c2b{{ctr, bnd}};
                                    transformed.push_back(substitute_term(th_, pq, c2b));
                                }
                            }
                        }
                        transformed.push_back(pq);

                        for (Term* tq : transformed) {
                            Term* mapped = simplify_chc_term(th_, substitute_term(th_, tq, prev_to_next));
                            if (!mapped || !mapped->is_quantified() || !mapped->as_quant()->is_forall()) continue;
                            bool pure = true;
                            for (TermVariable* fv : mapped->free_vars()) {
                                if (!nallowed.count(fv)) { pure = false; break; }
                            }
                            if (!pure) continue;
                            auto* mq = mapped->as_quant();
                            if (lemma_idx_[next_r].count(mq)) continue;
                            if (verify_inf_cached(next_r, mq)) {
                                if (add_lemma(next_r, INF_LEVEL, mq, true)) any_added = true;
                            } else if (!meta_n.counters.empty() && !meta_n.written_arrs.empty() &&
                                       mq->variables().size() == 1) {
                                // Tail-split forwarding ONLY when `mq` touches an array modified in `next_r`!
                                bool touches_written = false;
                                for (TermVariable* wa : meta_n.written_arrs) {
                                    if (term_contains_var(mq, wa)) { touches_written = true; break; }
                                }
                                if (touches_written) {
                                    for (TermVariable* nctr : meta_n.counters) {
                                        QuantifiedFormula* tail_q = try_narrow_to_tail(mq, nctr);
                                        if (tail_q && verify_inf_cached(next_r, tail_q)) {
                                            if (add_lemma(next_r, INF_LEVEL, tail_q, true)) any_added = true;
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
            return any_added;
        };

        // Helper: find matching INF_LEVEL 1-var quantified equality replacements for `(select src_arr src_idx)` on `r`.
        auto find_quant_eq_repls = [&](uint32_t r, Term* src_arr, Term* src_idx,
                                       std::vector<Term*>& out_repls) {
            TermSet seen_r;
            for (size_t li = 0; li < lemmas_[r].size(); ++li) {
                const LemmaRec& lr = lemmas_[r][li];
                if (!lr.is_quant || lr.max_level != INF_LEVEL) continue;
                Term* sf = strip_annotations(lr.formula);
                if (!sf->is_quantified() || !sf->as_quant()->is_forall() ||
                    sf->as_quant()->variables().size() != 1) continue;
                TermVariable* lqv = sf->as_quant()->variables()[0];
                Term* lbody = strip_annotations(sf->as_quant()->subformula());
                if (lbody->is_application() && lbody->as_app()->function()->name() == smtlib::IMPLIES &&
                    lbody->as_app()->num_params() == 2) {
                    lbody = strip_annotations(lbody->as_app()->param(1));
                }
                if (!lbody->is_application() || lbody->as_app()->function()->name() != smtlib::EQUALS ||
                    lbody->as_app()->num_params() != 2) continue;
                Term* e0 = strip_annotations(lbody->as_app()->param(0));
                Term* e1 = strip_annotations(lbody->as_app()->param(1));
                auto try_side = [&](Term* match_side, Term* repl_side) {
                    if (!match_side->is_application() ||
                        match_side->as_app()->function()->name() != smtlib::SELECT ||
                        match_side->as_app()->num_params() != 2) return;
                    if (strip_annotations(match_side->as_app()->param(0)) != src_arr) return;
                    Term* pat_idx = strip_annotations(match_side->as_app()->param(1));
                    SMTAffineTerm paff = SMTAffineTerm::from_term(pat_idx);
                    Rational cq = Rational::zero();
                    for (const auto& se : paff.summands()) {
                        if (se.key == lqv) { cq = se.value; break; }
                    }
                    if (!(cq == Rational::one() || cq == Rational::mone())) return;
                    SMTAffineTerm rest = paff;
                    rest.add(cq.negate(), lqv);
                    SMTAffineTerm mapped_q = SMTAffineTerm::from_term(src_idx);
                    mapped_q.add(Rational::mone(), rest);
                    if (cq == Rational::mone()) mapped_q.negate();
                    Term* mq_t = simplify_chc_term(th_, mapped_q.to_term(th_, is));
                    std::unordered_map<TermVariable*, Term*> lsub{{lqv, mq_t}};
                    Term* repl_val = simplify_chc_term(th_, substitute_term(th_, repl_side, lsub));
                    repl_val = transform_term(th_, repl_val, [&](Term* st) -> Term* {
                        if (st && st->is_application() &&
                            st->as_app()->function()->name() == smtlib::SELECT &&
                            st->as_app()->num_params() == 2 &&
                            st->as_app()->param(1)->sort()->real_sort()->is_int_sort()) {
                            Term* cidx = simplify_chc_term(
                                th_, SMTAffineTerm::from_term(st->as_app()->param(1)).to_term(th_, is));
                            if (cidx != st->as_app()->param(1)) {
                                return th_.term(st->as_app()->function(), st->as_app()->param(0), cidx);
                            }
                        }
                        return st;
                    });
                    if (repl_val && seen_r.insert(repl_val).second && out_repls.size() < 6) {
                        out_repls.push_back(repl_val);
                    }
                };
                try_side(e0, e1);
                try_side(e1, e0);
            }
        };

        // Mine verified write invariants from self-loops, interleaved with forward propagation
        // (up to 12 passes so chained copy1..9 / copyInitSum1..3 / swap / vector_diff cascade cleanly!).
        for (int pass = 0; pass < 12; ++pass) {
            if (is_cancelled()) return;
            bool progress = false;

            for (uint32_t r = 0; r < num_rels_; ++r) {
                if (is_cancelled()) return;
                const auto& meta = metas_[r];
                if (meta.arr_params.empty() || meta.counters.empty()) continue;
                const auto& params = prob_.rels[r].canonical_params;
                std::unordered_set<TermVariable*> pset(params.begin(), params.end());

                for (uint32_t cid : head_clauses_[r]) {
                    const HornClause& c = prob_.clauses[cid];
                    if (c.body.size() != 1 || c.body[0].rel_id != r) continue;
                    Term* cc = clause_constraint(c);

                    std::unordered_map<TermVariable*, std::vector<Term*>> defs;
                    extract_guarded_eqs(cc, defs);
                    std::unordered_set<TermVariable*> bvars;
                    std::unordered_map<TermVariable*, Term*> b2c;
                    for (size_t i = 0; i < c.body[0].args.size() && i < params.size(); ++i) {
                        Term* ba = strip_annotations(c.body[0].args[i]);
                        if (ba->is_variable()) {
                            bvars.insert(ba->as_var());
                            b2c[ba->as_var()] = params[i];
                        }
                    }

                    struct StoreRec {
                        TermVariable* arr = nullptr;
                        Term* idx_c = nullptr;
                        Term* val_raw = nullptr;
                        Term* val_c = nullptr;
                    };
                    std::vector<StoreRec> stores;
                    TermSet vis;
                    std::vector<Term*> stk{cc};
                    for (Term* ha : c.head->args) stk.push_back(ha);
                    while (!stk.empty()) {
                        Term* t = strip_annotations(stk.back());
                        stk.pop_back();
                        if (!t || !vis.insert(t).second || !t->is_application()) continue;
                        auto* app = t->as_app();
                        if (app->function()->name() == smtlib::STORE && app->num_params() == 3) {
                            Term* ar = substitute_term(th_, resolve_local_def(th_, app->param(0), defs, bvars), b2c);
                            Term* ir = simplify_chc_term(th_, substitute_term(th_, resolve_local_def(th_, app->param(1), defs, bvars), b2c));
                            Term* vr_raw = strip_annotations(app->param(2));
                            Term* vr = simplify_chc_term(th_, substitute_term(th_, resolve_local_def(th_, vr_raw, defs, bvars), b2c));
                            if (ar->is_variable() && pset.count(ar->as_var()) && ir->sort()->real_sort()->is_int_sort()) {
                                stores.push_back(StoreRec{ar->as_var(), ir, vr_raw, vr});
                            }
                        }
                        for (Term* p : app->parameters()) stk.push_back(p);
                    }

                    auto try_seed_with_strides = [&](Term* base_t, TermVariable* ctr, Term* body_q) -> bool {
                        Term* guard_q = th_.mk_and(th_.term(leq_f, base_t, qv),
                                                   th_.term(lt_f, qv, th_.term(plus_f, base_t, ctr)));
                        if (try_seed_quant(r, guard_q, body_q)) return true;
                        for (int64_t st : meta.strides) {
                            if (st <= 1) continue;
                            Term* st_t = th_.numeral(st, is);
                            Term* mod_eq = th_.mk_eq(th_.term(mod_f, th_.term(minus_f, qv, base_t), st_t), zero);
                            Term* sguard = th_.mk_and(std::array<Term*, 3>{
                                th_.term(leq_f, base_t, qv), th_.term(lt_f, qv, th_.term(plus_f, base_t, ctr)), mod_eq});
                            if (try_seed_quant(r, sguard, body_q)) return true;
                        }
                        return false;
                    };

                    auto has_seeded_quant = [&](Term* base_t, TermVariable* ctr, Term* body_q) -> bool {
                        Term* guard_q = th_.mk_and(th_.term(leq_f, base_t, qv),
                                                   th_.term(lt_f, qv, th_.term(plus_f, base_t, ctr)));
                        Term* inner = simplify_chc_term(th_, th_.mk_implies(guard_q, body_q));
                        if (!inner) return false;
                        return lemma_idx_[r].count(th_.forall(qarr, inner)) > 0;
                    };

                    auto param_pos = [&](TermVariable* v) -> size_t {
                        for (size_t i = 0; i < params.size(); ++i) {
                            if (params[i] == v) return i;
                        }
                        return params.size();
                    };

                    for (TermVariable* ctr : meta.counters) {
                        // 1. Single-array store write: arr[base + ctr] = val_c (constant, param, select-copy, or expr)
                        for (const StoreRec& sr : stores) {
                            Term* ctr_as_q = nullptr;
                            Term* base_t = extract_base_for_ctr(sr.idx_c, ctr, ctr_as_q);
                            if (!base_t || !ctr_as_q) continue;
                            bool val_pure = true;
                            for (TermVariable* fv : sr.val_c->free_vars()) {
                                if (!pset.count(fv)) { val_pure = false; break; }
                            }
                            if (!val_pure) {
                                // 1b. Constrained nondet local write (`val_raw` constrained by running head param
                                //     or direct/conditional inequalities such as `(ite (< i k) (<= v 0) (>= v 1))`).
                                if (sr.val_raw && sr.val_raw->is_variable() &&
                                    sr.val_raw->sort()->real_sort()->is_int_sort()) {
                                    TermVariable* lv = sr.val_raw->as_var();
                                    Term* sel_q = th_.term(th_.get_select_fun(sr.arr->sort()), sr.arr, qv);
                                    Term* guard_q = th_.mk_and(th_.term(leq_f, base_t, qv),
                                                               th_.term(lt_f, qv, th_.term(plus_f, base_t, ctr)));
                                    // Running head parameter bound (`a[i] = nxt`, `head_param_k' = nxt`):
                                    // test `a[q] <= params[k]` (running max) and `a[q] >= params[k]` (running min).
                                    for (uint32_t pi : meta.int_params) {
                                        if (pi < c.head->args.size() &&
                                            resolve_local_def(th_, c.head->args[pi], defs, std::unordered_set<TermVariable*>{lv}) == lv) {
                                            if (try_seed_quant(r, guard_q, th_.term(leq_f, sel_q, params[pi]))) progress = true;
                                            if (try_seed_quant(r, guard_q, th_.term(leq_f, params[pi], sel_q))) progress = true;
                                        }
                                    }
                                    // Direct / conditional value predicates on `lv` in `cc`.
                                    std::unordered_map<TermVariable*, Term*> vsub = b2c;
                                    vsub[lv] = sel_q;
                                    auto map_to_q = [&](Term* t) -> Term* {
                                        Term* r1 = substitute_term(th_, t, vsub);
                                        std::unordered_map<TermVariable*, Term*> csub{{ctr, ctr_as_q}};
                                        return simplify_chc_term(th_, substitute_term(th_, r1, csub));
                                    };
                                    std::vector<Term*> cc_conjs;
                                    flatten_conjunction(cc, cc_conjs);
                                    for (Term* cj : cc_conjs) {
                                        Term* s = strip_annotations(cj);
                                        if (!s || !term_contains_var(s, lv) || !s->is_application()) continue;
                                        auto* ca = s->as_app();
                                        std::string_view cnm = ca->function()->name();
                                        if (cnm == smtlib::ITE && ca->num_params() == 3) {
                                            Term* c_q = map_to_q(ca->param(0));
                                            Term* t_q = map_to_q(ca->param(1));
                                            Term* e_q = map_to_q(ca->param(2));
                                            if (!term_contains_var(c_q, lv)) {
                                                if (try_seed_quant(r, th_.mk_and(guard_q, c_q), t_q)) progress = true;
                                                if (try_seed_quant(r, th_.mk_and(guard_q, th_.mk_not(c_q)), e_q)) progress = true;
                                            }
                                        } else if (cnm == smtlib::IMPLIES && ca->num_params() == 2 &&
                                                   !term_contains_var(ca->param(0), lv) && term_contains_var(ca->param(1), lv)) {
                                            Term* c_q = map_to_q(ca->param(0));
                                            Term* p_q = map_to_q(ca->param(1));
                                            if (try_seed_quant(r, th_.mk_and(guard_q, c_q), p_q)) progress = true;
                                        } else if (cnm == smtlib::LEQ || cnm == smtlib::LT ||
                                                   cnm == smtlib::GEQ || cnm == smtlib::GT) {
                                            Term* p_q = map_to_q(s);
                                            if (try_seed_quant(r, guard_q, p_q)) progress = true;
                                        }
                                    }
                                }
                                continue;
                            }

                            std::unordered_map<TermVariable*, Term*> csub{{ctr, ctr_as_q}};
                            Term* val_q = canon_select_indices(simplify_chc_term(th_, substitute_term(th_, sr.val_c, csub)));
                            Term* sel_q = th_.term(th_.get_select_fun(sr.arr->sort()), sr.arr, qv);

                            // Multi-select (1..3 selects) transitive composition FIRST so closed-form
                            // select-free invariants (e.g. `a_k[q] = 42`, `b[q] = q - V`) supersede
                            // quadratic copy chains (`a_k[q] = a_{k-1}[...]`).
                            bool got_closed_form = false;
                            std::vector<ApplicationTerm*> val_sels;
                            collect_select_terms(val_q, val_sels);
                            if (!val_sels.empty() && val_sels.size() <= 3) {
                                std::vector<std::vector<Term*>> per_sel_repls(val_sels.size());
                                bool any_repl = false;
                                for (size_t si = 0; si < val_sels.size(); ++si) {
                                    find_quant_eq_repls(r, strip_annotations(val_sels[si]->param(0)),
                                                        strip_annotations(val_sels[si]->param(1)),
                                                        per_sel_repls[si]);
                                    // Prefer select-free replacements first
                                    std::stable_sort(per_sel_repls[si].begin(), per_sel_repls[si].end(),
                                                     [](Term* a, Term* b) {
                                                         return !term_contains_array(a) && term_contains_array(b);
                                                     });
                                    if (!per_sel_repls[si].empty()) any_repl = true;
                                }
                                if (any_repl) {
                                    auto try_composed_val = [&](const TermMap& sm) {
                                        if (got_closed_form) return;
                                        Term* comp_val = simplify_chc_term(th_, substitute_terms_map(th_, val_q, sm));
                                        if (comp_val->sort()->real_sort()->is_int_sort()) {
                                            comp_val = simplify_chc_term(
                                                th_, SMTAffineTerm::from_term(comp_val).to_term(th_, is));
                                        }
                                        Term* eq_c = th_.mk_eq(sel_q, comp_val);
                                        bool is_cf = !term_contains_array(comp_val);
                                        if (has_seeded_quant(base_t, ctr, eq_c)) {
                                            if (is_cf) got_closed_form = true;
                                            return;
                                        }
                                        if (try_seed_with_strides(base_t, ctr, eq_c)) {
                                            progress = true;
                                            if (is_cf) got_closed_form = true;
                                        }
                                    };
                                    // When >= 2 selects ALL have replacements (e.g. `b[i] - a[i]`), try combined FIRST!
                                    if (val_sels.size() >= 2) {
                                        bool all_have = true;
                                        for (size_t si = 0; si < val_sels.size(); ++si) {
                                            if (per_sel_repls[si].empty()) { all_have = false; break; }
                                        }
                                        if (all_have) {
                                            size_t combo_budget = 16;
                                            TermMap sm;
                                            std::function<void(size_t)> dfs = [&](size_t idx) {
                                                if (combo_budget == 0 || got_closed_form) return;
                                                if (idx == val_sels.size()) {
                                                    --combo_budget;
                                                    try_composed_val(sm);
                                                    return;
                                                }
                                                for (Term* rv : per_sel_repls[idx]) {
                                                    sm[val_sels[idx]] = rv;
                                                    dfs(idx + 1);
                                                    if (combo_budget == 0 || got_closed_form) return;
                                                }
                                            };
                                            dfs(0);
                                        }
                                    }
                                    // Try single-select replacements
                                    for (size_t si = 0; si < val_sels.size() && !got_closed_form; ++si) {
                                        for (Term* rv : per_sel_repls[si]) {
                                            TermMap sm{{val_sels[si], rv}};
                                            try_composed_val(sm);
                                            if (got_closed_form) break;
                                        }
                                    }
                                }
                            }

                            if (!got_closed_form) {
                                Term* eq_q = th_.mk_eq(sel_q, val_q);
                                if (!has_seeded_quant(base_t, ctr, eq_q) &&
                                    try_seed_with_strides(base_t, ctr, eq_q)) {
                                    progress = true;
                                }
                            }
                        }

                        // 2. Multi-array simultaneous write relations (2-array copy AND k-array arithmetic
                        //    combinations like `a[i]=x, b[i]=y, c[i]=x-y` in vector_difference!).
                        std::unordered_set<TermVariable*> written_locals = bvars;
                        std::vector<std::tuple<TermVariable*, TermVariable*, Term*>> local_writers; // (val_var, arr, base_t)
                        for (const StoreRec& sr : stores) {
                            Term* c_expr = nullptr;
                            Term* b_t = extract_base_for_ctr(sr.idx_c, ctr, c_expr);
                            if (b_t && sr.val_raw && sr.val_raw->is_variable() && !bvars.count(sr.val_raw->as_var())) {
                                written_locals.insert(sr.val_raw->as_var());
                                local_writers.emplace_back(sr.val_raw->as_var(), sr.arr, b_t);
                            }
                        }
                        if (!local_writers.empty()) {
                            for (const StoreRec& sr : stores) {
                                Term* c_q = nullptr;
                                Term* b_t = extract_base_for_ctr(sr.idx_c, ctr, c_q);
                                if (!b_t || !c_q || !sr.val_raw) continue;
                                // Resolve `sr.val_raw` stopping at `bvars U written_locals` (excluding self!).
                                std::unordered_set<TermVariable*> stops = written_locals;
                                bool direct_shared_local = false;
                                if (sr.val_raw->is_variable()) {
                                    // Canonical symmetry breaking: if two arrays write the exact same
                                    // unconstrained local var, emit ONLY the canonical direction!
                                    bool has_higher_partner = false;
                                    for (const auto& [lv, larr, _] : local_writers) {
                                        if (lv == sr.val_raw->as_var() && larr != sr.arr) {
                                            direct_shared_local = true;
                                            if (param_pos(sr.arr) < param_pos(larr)) {
                                                has_higher_partner = true;
                                            }
                                        }
                                    }
                                    if (direct_shared_local && !has_higher_partner) continue;
                                    if (!direct_shared_local) stops.erase(sr.val_raw->as_var());
                                }
                                Term* res = resolve_local_def(th_, sr.val_raw, defs, stops);
                                std::unordered_map<TermVariable*, Term*> lsub = b2c;
                                bool used_writer = false;
                                for (const auto& [lv, larr, lb] : local_writers) {
                                    if (larr == sr.arr || !term_contains_var(res, lv)) continue;
                                    if (direct_shared_local && param_pos(sr.arr) >= param_pos(larr)) continue;
                                    Term* idx_other = simplify_chc_term(th_, th_.term(plus_f, lb, c_q));
                                    lsub[lv] = th_.term(th_.get_select_fun(larr->sort()), larr, idx_other);
                                    used_writer = true;
                                }
                                if (!used_writer) continue;
                                Term* val_q = simplify_chc_term(th_, substitute_term(th_, res, lsub));
                                std::unordered_map<TermVariable*, Term*> csub{{ctr, c_q}};
                                val_q = simplify_chc_term(th_, substitute_term(th_, val_q, csub));
                                Term* sel_q = th_.term(th_.get_select_fun(sr.arr->sort()), sr.arr, qv);
                                if (try_seed_with_strides(b_t, ctr, th_.mk_eq(sel_q, val_q))) progress = true;
                            }
                        }
                    }
                }
            }

            if (forward_propagate()) progress = true;
            if (!progress) break;
        }
    }

    // =========================================================================
    // Quic3 Quantified Lemma Generalization, Range Widening & Backward Transfer
    // =========================================================================

    // Try transferring a quantified candidate `Q` from `rel_id` backwards across a failing
    // incoming clause `in_cid` (from `prev_rel` -> `rel_id`), supporting bound->counter replacement,
    // scalar exit-condition guards (e.g. `flag != 0 => Q`), and companion `flag == 0` invariants!
    bool try_backward_quant_transfer(uint32_t rel_id,
                                     uint32_t body_lvl,
                                     QuantifiedFormula* cand_q,
                                     const std::vector<uint32_t>& failed_incoming,
                                     std::unordered_set<uint32_t>& vis_rels,
                                     uint32_t depth) {
        if (depth >= 10 || failed_incoming.empty() || is_cancelled()) return false;
        vis_rels.insert(rel_id);

        bool all_helped = true;
        for (uint32_t cid : failed_incoming) {
            const HornClause& c = prob_.clauses[cid];
            if (c.body.size() != 1) { all_helped = false; continue; }
            uint32_t prev_rel = c.body[0].rel_id;
            if (vis_rels.count(prev_rel)) { all_helped = false; continue; }

            const RelArrayMeta::IncomingMap* imap = nullptr;
            for (const auto& im : metas_[rel_id].incoming_maps) {
                if (im.clause_id == cid) { imap = &im; break; }
            }
            if (!imap) { all_helped = false; continue; }

            Term* mapped = simplify_chc_term(th_, substitute_term(th_, cand_q, imap->head_to_body_arg));
            if (!mapped || !mapped->is_quantified() || !mapped->as_quant()->is_forall()) {
                all_helped = false;
                continue;
            }
            const auto& prev_params = prob_.rels[prev_rel].canonical_params;
            std::unordered_set<TermVariable*> prev_allowed(prev_params.begin(), prev_params.end());
            bool pure_mapped = true;
            for (TermVariable* fv : mapped->free_vars()) {
                if (!prev_allowed.count(fv)) { pure_mapped = false; break; }
            }

            std::vector<QuantifiedFormula*> prev_cands;
            TermSet seen_pc;
            auto push_pc = [&](Term* t) {
                if (!t) return;
                t = simplify_chc_term(th_, t);
                if (!t || !t->is_quantified() || !t->as_quant()->is_forall()) return;
                for (TermVariable* fv : t->free_vars()) {
                    if (!prev_allowed.count(fv)) return;
                }
                if (seen_pc.insert(t).second) prev_cands.push_back(t->as_quant());
            };

            auto wrap_with_cond = [&](QuantifiedFormula* q, Term* cond) -> QuantifiedFormula* {
                if (!q || !cond) return nullptr;
                Term* sub = strip_annotations(q->subformula());
                Term* inner = nullptr;
                if (sub->is_application() && sub->as_app()->function()->name() == smtlib::IMPLIES &&
                    sub->as_app()->num_params() == 2) {
                    inner = th_.mk_implies(th_.mk_and(cond, sub->as_app()->param(0)), sub->as_app()->param(1));
                } else {
                    inner = th_.mk_implies(cond, sub);
                }
                return th_.forall(q->variables(), simplify_chc_term(th_, inner));
            };

            if (pure_mapped) {
                std::vector<Term*> base_variants;
                // Priority 1: replace loop exit bound `P` (var, const, or expr) by `prev_rel`'s loop counter `E`!
                for (const auto& [ctr, bnd] : imap->exit_bound_pairs) {
                    if (bnd->is_variable() && term_contains_var(mapped, bnd->as_var())) {
                        std::unordered_map<TermVariable*, Term*> rsub{{bnd->as_var(), ctr}};
                        base_variants.push_back(substitute_term(th_, mapped, rsub));
                    } else if (!bnd->is_variable()) {
                        TermMap rmap{{bnd, ctr}};
                        Term* rep = substitute_terms_map(th_, mapped, rmap);
                        if (rep != mapped) base_variants.push_back(rep);
                    }
                }
                for (TermVariable* ctr : metas_[prev_rel].counters) {
                    for (Term* bnd : metas_[prev_rel].bounds) {
                        if (bnd->is_variable() && term_contains_var(mapped, bnd->as_var())) {
                            std::unordered_map<TermVariable*, Term*> rsub{{bnd->as_var(), ctr}};
                            base_variants.push_back(substitute_term(th_, mapped, rsub));
                        } else if (!bnd->is_variable()) {
                            TermMap rmap{{bnd, ctr}};
                            Term* rep = substitute_terms_map(th_, mapped, rmap);
                            if (rep != mapped) base_variants.push_back(rep);
                        }
                    }
                }
                // Priority 2: mapped formula directly (for copy/pass-through/search phases)
                base_variants.push_back(mapped);

                for (Term* bv : base_variants) push_pc(bv);
                // Priority 3: guard variants with scalar exit conditions (e.g. `(not (= flag 0)) => Q`)!
                for (Term* ec : imap->exit_conds) {
                    for (Term* bv : base_variants) {
                        Term* sbv = simplify_chc_term(th_, bv);
                        if (sbv && sbv->is_quantified() && sbv->as_quant()->is_forall()) {
                            push_pc(wrap_with_cond(sbv->as_quant(), ec));
                        }
                    }
                }
            }

            bool proved_prev = false;
            for (QuantifiedFormula* pc : prev_cands) {
                if (is_cancelled()) return false;
                if (lemma_idx_[prev_rel].count(pc)) {
                    proved_prev = true;
                    break;
                }
                auto fit = failed_quant_epoch_[prev_rel].find(pc);
                if (fit != failed_quant_epoch_[prev_rel].end() && fit->second == rel_epoch_[prev_rel]) {
                    continue;
                }
                std::vector<uint32_t> sub_failed;
                if (verify_quant_candidate(prev_rel, INF_LEVEL, pc, &sub_failed)) {
                    add_lemma(prev_rel, INF_LEVEL, pc, true);
                    proved_prev = true;
                    break;
                }
                if (!sub_failed.empty() &&
                    try_backward_quant_transfer(prev_rel, body_lvl, pc, sub_failed, vis_rels, depth + 1)) {
                    if (verify_quant_candidate(prev_rel, INF_LEVEL, pc)) {
                        add_lemma(prev_rel, INF_LEVEL, pc, true);
                        proved_prev = true;
                        break;
                    }
                }
                failed_quant_epoch_[prev_rel][pc] = rel_epoch_[prev_rel];
            }
            // Companion search-loop pattern: if `imap->exit_conds` has a flag condition `ec`
            // (e.g., `(not (= flag 0))`), try seeding the complementary `not(ec) => Q[pos -> ctr]`
            // on `prev_rel` first (e.g., `flag == 0 => forall q in [base, base+ctr). a[q] != key`),
            // then retry proving `ec => Q`!
            if (!proved_prev && pure_mapped && !imap->exit_conds.empty() && !metas_[prev_rel].counters.empty()) {
                for (Term* ec : imap->exit_conds) {
                    Term* neg_ec = simplify_chc_term(th_, th_.mk_not(ec));
                    // Replace any non-base, non-counter Int param occurring in `mapped`'s guard with `prev_rel`'s counter
                    bool seeded_companion = false;
                    for (TermVariable* ctr : metas_[prev_rel].counters) {
                        for (uint32_t pi : metas_[prev_rel].int_params) {
                            TermVariable* pv = prev_params[pi];
                            if (pv == ctr || !term_contains_var(mapped, pv)) continue;
                            if (std::find(metas_[prev_rel].base_ptrs.begin(),
                                          metas_[prev_rel].base_ptrs.end(), pv) != metas_[prev_rel].base_ptrs.end()) {
                                continue;
                            }
                            std::unordered_map<TermVariable*, Term*> p2c{{pv, ctr}};
                            Term* rep = simplify_chc_term(th_, substitute_term(th_, mapped, p2c));
                            if (!rep || !rep->is_quantified() || !rep->as_quant()->is_forall()) continue;
                            QuantifiedFormula* comp = wrap_with_cond(rep->as_quant(), neg_ec);
                            if (comp && !lemma_idx_[prev_rel].count(comp) &&
                                verify_quant_candidate(prev_rel, INF_LEVEL, comp)) {
                                add_lemma(prev_rel, INF_LEVEL, comp, true);
                                seeded_companion = true;
                            }
                        }
                    }
                    if (seeded_companion) {
                        for (QuantifiedFormula* pc : prev_cands) {
                            if (lemma_idx_[prev_rel].count(pc) || verify_quant_candidate(prev_rel, INF_LEVEL, pc)) {
                                add_lemma(prev_rel, INF_LEVEL, pc, true);
                                proved_prev = true;
                                break;
                            }
                        }
                        if (proved_prev) break;
                    }
                }
            }
            if (!proved_prev) all_helped = false;
        }
        return all_helped;
    }

    // Minimize the guard of a verified 1-var or 2-var quantified lemma
    // `(forall ((q1 S) ...) (=> (and g1 .. gk) body))` by dropping redundant guard conjuncts.
    QuantifiedFormula* minimize_quant_guard(uint32_t rel_id,
                                            uint32_t target_lvl,
                                            QuantifiedFormula* q) const {
        if (!q || !q->is_forall() || q->variables().empty() || q->variables().size() > 2) return q;
        Term* sub = strip_annotations(q->subformula());
        if (!sub->is_application() || sub->as_app()->function()->name() != smtlib::IMPLIES ||
            sub->as_app()->num_params() != 2) {
            return q;
        }
        std::vector<Term*> g_lits;
        flatten_conjunction(sub->as_app()->param(0), g_lits);
        Term* body = sub->as_app()->param(1);
        if (g_lits.size() <= 1) {
            // Try dropping guard completely -> unguarded `(forall ((q S)) body)`
            Term* unguarded = th_.forall(q->variables(), body);
            if (verify_quant_candidate(rel_id, target_lvl, unguarded->as_quant())) {
                return unguarded->as_quant();
            }
            return q;
        }

        QuantifiedFormula* best = q;
        for (size_t i = 0; i < g_lits.size();) {
            std::vector<Term*> trial;
            trial.reserve(g_lits.size() - 1);
            for (size_t j = 0; j < g_lits.size(); ++j) {
                if (j != i) trial.push_back(g_lits[j]);
            }
            Term* ng = trial.empty() ? body : th_.mk_implies(mk_conj(th_, trial), body);
            QuantifiedFormula* tq = th_.forall(q->variables(), ng);
            if (verify_quant_candidate(rel_id, target_lvl, tq)) {
                g_lits.swap(trial);
                best = tq;
            } else {
                ++i;
            }
        }
        return best;
    }

    // Attempt Quic3 quantified generalization from a newly blocked cube `cube_lits` on `rel_id`.
    // Returns true if an inductive or level-valid quantified lemma was learned.
    bool try_generalize_quantified(uint32_t rel_id,
                                   uint32_t body_lvl,
                                   uint32_t learned_lvl,
                                   const std::vector<Term*>& cube_lits) {
        if (!cfg_.use_quant_gen || is_cancelled()) return false;
        const auto& meta = metas_[rel_id];
        if (meta.arr_params.empty() || cube_lits.empty()) return false;

        const auto& cparams = prob_.rels[rel_id].canonical_params;
        std::unordered_set<TermVariable*> arr_param_set;
        for (uint32_t ai : meta.arr_params) arr_param_set.insert(cparams[ai]);

        // Partition cube_lits into array-property literals (mentioning select on an array param)
        // and side-condition literals (index bounds, counters, scalar predicates).
        std::vector<Term*> prop_lits, side_lits;
        std::vector<ApplicationTerm*> arr_selects;
        for (Term* l : cube_lits) {
            std::vector<ApplicationTerm*> sels;
            collect_select_terms(l, sels);
            bool touches_arr_param = false;
            for (ApplicationTerm* s : sels) {
                Term* base = strip_annotations(s->param(0));
                if (base->is_variable() && arr_param_set.count(base->as_var())) {
                    touches_arr_param = true;
                    arr_selects.push_back(s);
                }
            }
            if (touches_arr_param) prop_lits.push_back(l);
            else side_lits.push_back(l);
        }
        if (prop_lits.empty() || arr_selects.empty()) return false;

        // Deduplicate (array_var, idx_term) pairs
        struct ArrRead {
            TermVariable* arr = nullptr;
            Term* idx = nullptr;
            ApplicationTerm* sel = nullptr;
        };
        std::vector<ArrRead> reads;
        TermSet seen_sel;
        for (ApplicationTerm* s : arr_selects) {
            if (!seen_sel.insert(s).second) continue;
            Term* b = strip_annotations(s->param(0));
            if (b->is_variable() && arr_param_set.count(b->as_var())) {
                reads.push_back(ArrRead{b->as_var(), strip_annotations(s->param(1)), s});
            }
        }
        if (reads.empty()) return false;

        Sort* idx_s = reads[0].idx->sort()->real_sort();
        TermVariable* qv = get_canonical_qvar(idx_s);
        Term* good_prop = negate_cube_to_lemma(th_, prop_lits);

        std::vector<QuantifiedFormula*> cand_qs;
        TermSet seen_cand;
        auto push_cand = [&](Term* guard, Term* body_q) {
            if (!body_q || !term_contains_var(body_q, qv)) return;
            Term* inner = (guard && guard != th_.true_term()) ? th_.mk_implies(guard, body_q) : body_q;
            inner = simplify_chc_term(th_, inner);
            if (!inner || inner == th_.true_term() || !term_contains_var(inner, qv)) return;
            std::array<TermVariable*, 1> qarr{qv};
            QuantifiedFormula* qf = th_.forall(qarr, inner);
            if (!lemma_idx_[rel_id].count(qf) && seen_cand.insert(qf).second) {
                cand_qs.push_back(qf);
            }
        };

        auto subst_rg = [&](const RangeGuard& rg) -> Term* {
            if (!rg.guard || !rg.q_var) return th_.true_term();
            if (!rg.q_var->sort()->real_sort()->equals_sort(idx_s)) return nullptr;
            std::unordered_map<TermVariable*, Term*> sm{{rg.q_var, qv}};
            return substitute_term(th_, rg.guard, sm);
        };

        // Helper for 2-var universal candidates (prioritized BEFORE 1-var for 2D nested selects
        // and same-array 2-select relational cubes like sortedness/strict-mono/partition/injectivity!).
        auto emit_two_var_cands = [&](bool nested_only) {
            if (!cfg_.use_two_var_quant || !idx_s->is_int_sort()) return;
            Sort* is = th_.int_sort();
            Sort* i2[2] = {is, is};
            FunctionSymbol* leq_f = th_.get_function(smtlib::LEQ, i2);
            FunctionSymbol* lt_f = th_.get_function(smtlib::LT, i2);
            FunctionSymbol* plus_f = th_.get_function(smtlib::PLUS, i2);
            FunctionSymbol* minus_f = th_.get_function(smtlib::MINUS, i2);
            auto [q1, q2] = get_canonical_qvar_pair(is);
            std::array<TermVariable*, 2> q2arr{q1, q2};

            auto push_cand2 = [&](Term* guard, Term* body_2) {
                if (!body_2 || !term_contains_var(body_2, q1) || !term_contains_var(body_2, q2)) return;
                Term* inner = (guard && guard != th_.true_term()) ? th_.mk_implies(guard, body_2) : body_2;
                inner = simplify_chc_term(th_, inner);
                if (!inner || inner == th_.true_term() ||
                    !term_contains_var(inner, q1) || !term_contains_var(inner, q2)) return;
                QuantifiedFormula* qf = th_.forall(q2arr, inner);
                if (!lemma_idx_[rel_id].count(qf) && seen_cand.insert(qf).second) {
                    cand_qs.push_back(qf);
                }
            };
            auto subst_rg_var = [&](const RangeGuard& rg, TermVariable* target_q) -> Term* {
                if (!rg.guard || !rg.q_var) return th_.true_term();
                if (!rg.q_var->sort()->real_sort()->equals_sort(is)) return nullptr;
                std::unordered_map<TermVariable*, Term*> sm{{rg.q_var, target_q}};
                return substitute_term(th_, rg.guard, sm);
            };

            if (nested_only) {
                // C3. Nested 2D array select `(select (select arr_param idx1) idx2)` -> 2-var universal!
                for (Term* pl : prop_lits) {
                    std::vector<ApplicationTerm*> all_sels;
                    collect_select_terms(pl, all_sels);
                    for (ApplicationTerm* outer : all_sels) {
                        Term* inner_t = strip_annotations(outer->param(0));
                        if (!inner_t->is_application() ||
                            inner_t->as_app()->function()->name() != smtlib::SELECT ||
                            inner_t->as_app()->num_params() != 2) continue;
                        Term* arr_base = strip_annotations(inner_t->as_app()->param(0));
                        if (!arr_base->is_variable() || !arr_param_set.count(arr_base->as_var())) continue;
                        Term* i1 = strip_annotations(inner_t->as_app()->param(1));
                        Term* i2_t = strip_annotations(outer->param(1));
                        if (!i1->sort()->real_sort()->is_int_sort() || !i2_t->sort()->real_sort()->is_int_sort()) continue;
                        Term* inner_q = th_.term(th_.get_select_fun(arr_base->sort()), arr_base, q1);
                        Term* outer_q = th_.term(th_.get_select_fun(inner_q->sort()), inner_q, q2);
                        TermMap nrepl{{outer, outer_q}};
                        Term* body_2d = simplify_chc_term(th_, substitute_terms_map(th_, good_prop, nrepl));
                        push_cand2(th_.true_term(), body_2d);
                        for (size_t ri = 0; ri < std::min<size_t>(meta.range_guards.size(), 4); ++ri) {
                            Term* g1 = subst_rg_var(meta.range_guards[ri], q1);
                            Term* g2 = subst_rg_var(meta.range_guards[ri], q2);
                            if (g1 && g2) push_cand2(th_.mk_and(g1, g2), body_2d);
                        }
                        break;
                    }
                }
                return;
            }

            if (reads.size() == 2 && reads[0].idx != reads[1].idx &&
                reads[0].idx->sort()->real_sort()->is_int_sort() &&
                reads[1].idx->sort()->real_sort()->is_int_sort()) {
                Term* idx0 = reads[0].idx;
                Term* idx1 = reads[1].idx;
                TermMap repl2{
                    {reads[0].sel, th_.term(th_.get_select_fun(reads[0].arr->sort()), reads[0].arr, q1)},
                    {reads[1].sel, th_.term(th_.get_select_fun(reads[1].arr->sort()), reads[1].arr, q2)},
                };
                Term* body2 = simplify_chc_term(th_, substitute_terms_map(th_, good_prop, repl2));

                // C1. Side-lifted 2-var guard (direct + base-offset)
                if (!idx0->is_constant() && !idx1->is_constant() && !side_lits.empty()) {
                    TermMap ir{{idx0, q1}, {idx1, q2}};
                    std::vector<Term*> lifted;
                    bool touched = false;
                    for (Term* sl : side_lits) {
                        Term* nsl = simplify_chc_term(th_, substitute_terms_map(th_, sl, ir));
                        if (nsl != sl) touched = true;
                        lifted.push_back(nsl);
                    }
                    if (touched) push_cand2(mk_conj(th_, lifted), body2);

                    for (TermVariable* base : meta.base_ptrs) {
                        SMTAffineTerm o0 = SMTAffineTerm::from_term(idx0);
                        o0.add(Rational::mone(), base);
                        SMTAffineTerm o1 = SMTAffineTerm::from_term(idx1);
                        o1.add(Rational::mone(), base);
                        Term* v0 = simplify_chc_term(th_, o0.to_term(th_, is));
                        Term* v1 = simplify_chc_term(th_, o1.to_term(th_, is));
                        if (v0->is_variable() && v1->is_variable() && v0 != v1) {
                            TermMap bm{{v0, th_.term(minus_f, q1, base)}, {v1, th_.term(minus_f, q2, base)}};
                            std::vector<Term*> blifted;
                            bool bt = false;
                            for (Term* sl : side_lits) {
                                Term* nsl = simplify_chc_term(th_, substitute_terms_map(th_, sl, bm));
                                if (nsl != sl) bt = true;
                                blifted.push_back(nsl);
                            }
                            if (bt) push_cand2(mk_conj(th_, blifted), body2);
                        }
                    }
                }

                // C2. Ordered / strict / distinct / partitioned 2-var RangeGuard pairs
                Term* rel_le = th_.term(leq_f, q1, q2);
                Term* rel_lt = th_.term(lt_f, q1, q2);
                Term* rel_ge = th_.term(leq_f, q2, q1);
                Term* rel_gt = th_.term(lt_f, q2, q1);
                Term* rel_neq = th_.mk_not(th_.mk_eq(q1, q2));

                const size_t max_rg2 = std::min<size_t>(meta.range_guards.size(), 6);
                for (size_t ri = 0; ri < max_rg2; ++ri) {
                    const RangeGuard& rg = meta.range_guards[ri];
                    Term* g1 = subst_rg_var(rg, q1);
                    Term* g2 = subst_rg_var(rg, q2);
                    if (!g1 || !g2) continue;
                    push_cand2(th_.mk_and(std::array<Term*, 3>{g1, g2, rel_le}), body2);
                    push_cand2(th_.mk_and(std::array<Term*, 3>{g1, g2, rel_lt}), body2);
                    push_cand2(th_.mk_and(std::array<Term*, 3>{g1, g2, rel_ge}), body2);
                    push_cand2(th_.mk_and(std::array<Term*, 3>{g1, g2, rel_gt}), body2);
                    push_cand2(th_.mk_and(std::array<Term*, 3>{g1, g2, rel_neq}), body2);
                    if (reads[0].arr != reads[1].arr) {
                        push_cand2(th_.mk_and(g1, g2), body2);
                    }
                    // Partitioned split `lo <= q1 < mid <= q2 < hi` using counters & Int params as pivot `mid`!
                    for (uint32_t pi : meta.int_params) {
                        TermVariable* piv = cparams[pi];
                        if (static_cast<Term*>(piv) == rg.upper || static_cast<Term*>(piv) == rg.base) continue;
                        if (std::find(meta.base_ptrs.begin(), meta.base_ptrs.end(), piv) != meta.base_ptrs.end()) {
                            continue;
                        }
                        Term* mid = rg.base ? th_.term(plus_f, rg.base, piv) : static_cast<Term*>(piv);
                        push_cand2(th_.mk_and(std::array<Term*, 4>{
                                       g1, g2, th_.term(lt_f, q1, mid), th_.term(leq_f, mid, q2)}),
                                   body2);
                    }
                }
                // Unguarded relational properties (whole-array sortedness / strict mono / injectivity)
                push_cand2(rel_le, body2);
                push_cand2(rel_lt, body2);
                push_cand2(rel_neq, body2);
            }
        };

        // Prioritize 2D nested selects BEFORE 1-var Family A so 2D array invariants don't pin inner index!
        emit_two_var_cands(/*nested_only=*/true);

        // --- Candidate Family A: Single-Array (or Same-Index) Universal Abstraction ---
        bool same_idx = true;
        for (size_t i = 1; i < reads.size(); ++i) {
            if (reads[i].idx != reads[0].idx) { same_idx = false; break; }
        }
        if (same_idx) {
            Term* idx0 = reads[0].idx;
            // Select-targeted replacement: replace ONLY `(select arr_k idx0)` -> `(select arr_k qv)`
            // so constants like `0` in `(> (select g 0) 0)` are never corrupted into `(> (select g q) q)`!
            TermMap sel_repl;
            for (const ArrRead& rd : reads) {
                sel_repl[rd.sel] = th_.term(th_.get_select_fun(rd.arr->sort()), rd.arr, qv);
            }
            Term* body_sel = simplify_chc_term(th_, substitute_terms_map(th_, good_prop, sel_repl));

            // 1. Unguarded universal (e.g., `splitting3`, `splitting4`)
            push_cand(th_.true_term(), body_sel);

            // 2. Side-lifted guard when `idx0` is non-constant and appears in `side_lits`
            if (!idx0->is_constant() && !side_lits.empty()) {
                TermMap idx_repl{{idx0, qv}};
                std::vector<Term*> lifted_g;
                bool any_touched = false;
                for (Term* sl : side_lits) {
                    Term* nsl = simplify_chc_term(th_, substitute_terms_map(th_, sl, idx_repl));
                    if (nsl != sl) any_touched = true;
                    lifted_g.push_back(nsl);
                }
                if (any_touched) {
                    push_cand(mk_conj(th_, lifted_g), body_sel);
                }
            }

            // 3. Pre-analyzed RangeGuards (`L <= q < L + E`, `L <= q < L + P`, `0 <= q < E`, strided, etc.)
            //    Prioritize guards whose base pointer occurs in `idx0`!
            if (idx_s->is_int_sort()) {
                for (const RangeGuard& rg : meta.range_guards) {
                    if (rg.base && rg.base->is_variable() && term_contains_var(idx0, rg.base->as_var())) {
                        if (Term* gq = subst_rg(rg)) push_cand(gq, body_sel);
                    }
                }
                for (const RangeGuard& rg : meta.range_guards) {
                    if (!(rg.base && rg.base->is_variable() && term_contains_var(idx0, rg.base->as_var()))) {
                        if (Term* gq = subst_rg(rg)) push_cand(gq, body_sel);
                    }
                }

                // 4. Offset-dependent value properties (e.g., `a[L + i] = i` or `a[L + i] = 2 * i`):
                //    if `idx0` is `(+ base off)` where `off` is a param or non-const, substitute
                //    `off -> (- q base)` inside `body_sel` as well!
                SMTAffineTerm iaff = SMTAffineTerm::from_term(idx0);
                for (const RangeGuard& rg : meta.range_guards) {
                    if (!rg.base) continue;
                    // Check if `idx0 - base` is a single variable or constant that also appears in `body_sel`
                    SMTAffineTerm off = iaff;
                    off.add(Rational::mone(), SMTAffineTerm::from_term(rg.base));
                    Term* off_t = simplify_chc_term(th_, off.to_term(th_, th_.int_sort()));
                    if (!off_t->is_constant() && off_t->is_variable() &&
                        term_contains_var(body_sel, off_t->as_var())) {
                        Term* q_minus_base = th_.term(
                            th_.get_function(smtlib::MINUS, std::array<Sort*, 2>{th_.int_sort(), th_.int_sort()}),
                            qv, rg.base);
                        TermMap om{{off_t, q_minus_base}};
                        Term* body_off = simplify_chc_term(th_, substitute_terms_map(th_, body_sel, om));
                        if (Term* gq = subst_rg(rg)) push_cand(gq, body_off);
                    }
                }

                // 5. Punctured / single-sided guards from `side_lits` (e.g., `q != k`, `q >= 0`, `q < n`)
                for (Term* sl : side_lits) {
                    if (idx0->is_constant()) continue;
                    TermMap idx_repl{{idx0, qv}};
                    Term* lifted = simplify_chc_term(th_, substitute_terms_map(th_, sl, idx_repl));
                    if (lifted != sl && term_contains_var(lifted, qv)) {
                        push_cand(lifted, body_sel);
                    }
                }

                // 6. Scalar-conditioned RangeGuards (when `side_lits` has a q-free precondition like `flag = 1`)
                std::vector<Term*> qfree_side;
                for (Term* sl : side_lits) {
                    if (idx0->is_constant() || !sl->is_application()) continue;
                    TermMap idx_repl{{idx0, qv}};
                    if (substitute_terms_map(th_, sl, idx_repl) == sl) {
                        qfree_side.push_back(sl);
                    }
                }
                if (!qfree_side.empty() && qfree_side.size() <= 2) {
                    Term* sc = mk_conj(th_, qfree_side);
                    for (size_t ri = 0; ri < std::min<size_t>(meta.range_guards.size(), 6); ++ri) {
                        if (Term* gq = subst_rg(meta.range_guards[ri])) {
                            push_cand(th_.mk_and(sc, gq), body_sel);
                        }
                    }
                }
            }

            // 7. Multi-sample anti-unification / range widening across concrete index samples!
            if (cfg_.use_range_widening && idx_s->is_int_sort()) {
                auto& slist = samples_[rel_id];
                // Check if another recorded sample has the same `arr` and `body_sel` shape at a different idx!
                for (const ArraySample& prev : slist) {
                    if (prev.arr_var != reads[0].arr || prev.idx_term == idx0) continue;
                    // Check structural match modulo placeholder qv
                    if (prev.prop_body && prev.prop_body->sort() == body_sel->sort()) {
                        // Compute difference between the two sampled indices (e.g. (L+1) - (L+0) = 1)
                        SMTAffineTerm d = SMTAffineTerm::from_term(idx0);
                        d.add(Rational::mone(), SMTAffineTerm::from_term(prev.idx_term));
                        if (d.is_constant() && !d.constant().is_zero()) {
                            // Found two shifted samples of the same array predicate!
                            // Synthesize `[min(idx0, prev.idx), max_counter)` guards prioritized from bases.
                            Term* lo_base = d.constant().signum() > 0 ? prev.idx_term : idx0;
                            Sort* is = th_.int_sort();
                            Sort* i2[2] = {is, is};
                            FunctionSymbol* leq_f = th_.get_function(smtlib::LEQ, i2);
                            FunctionSymbol* lt_f = th_.get_function(smtlib::LT, i2);
                            FunctionSymbol* plus_f = th_.get_function(smtlib::PLUS, i2);
                            for (TermVariable* ctr : meta.counters) {
                                push_cand(th_.mk_and(th_.term(leq_f, lo_base, qv),
                                                     th_.term(lt_f, qv, th_.term(plus_f, lo_base, ctr))),
                                          body_sel);
                                push_cand(th_.mk_and(th_.term(leq_f, lo_base, qv), th_.term(lt_f, qv, ctr)),
                                          body_sel);
                            }
                            for (Term* bnd : meta.bounds) {
                                push_cand(th_.mk_and(th_.term(leq_f, lo_base, qv),
                                                     th_.term(lt_f, qv, th_.term(plus_f, lo_base, bnd))),
                                          body_sel);
                                push_cand(th_.mk_and(th_.term(leq_f, lo_base, qv), th_.term(lt_f, qv, bnd)),
                                          body_sel);
                            }
                        }
                    }
                }
                if (slist.size() < 24) {
                    slist.push_back(ArraySample{negate_cube_to_lemma(th_, cube_lits), idx0, reads[0].arr,
                                                body_sel, side_lits});
                }
            }
        }

        // For two selects on the SAME array (`a[i] <= a[j]`, `a[i] != a[j]`), prioritize 2-var
        // relational candidates BEFORE 1-var shift/reverse coupling!
        const bool same_arr_pair = (!same_idx && reads.size() == 2 && reads[0].arr == reads[1].arr);
        if (same_arr_pair) {
            emit_two_var_cands(/*nested_only=*/false);
        }

        // --- Candidate Family B: Multi-Array Coupled Abstraction (copy, monotonic, reverse, swap) ---
        if (!same_idx && reads.size() >= 2 && idx_s->is_int_sort()) {
            Sort* is = th_.int_sort();
            Sort* i2[2] = {is, is};
            FunctionSymbol* plus_f = th_.get_function(smtlib::PLUS, i2);
            FunctionSymbol* minus_f = th_.get_function(smtlib::MINUS, i2);

            Term* idx0 = reads[0].idx;
            // Shift coupling: idx_k = idx0 + delta_k -> map idx0 -> qv, idx_k -> qv + delta_k
            TermMap shift_repl;
            shift_repl[reads[0].sel] = th_.term(th_.get_select_fun(reads[0].arr->sort()), reads[0].arr, qv);
            bool shift_ok = true;
            for (size_t i = 1; i < reads.size(); ++i) {
                SMTAffineTerm delta = SMTAffineTerm::from_term(reads[i].idx);
                delta.add(Rational::mone(), SMTAffineTerm::from_term(idx0));
                Term* delta_t = simplify_chc_term(th_, delta.to_term(th_, is));
                Term* mapped_i = simplify_chc_term(th_, th_.term(plus_f, qv, delta_t));
                shift_repl[reads[i].sel] = th_.term(th_.get_select_fun(reads[i].arr->sort()), reads[i].arr, mapped_i);
            }
            if (shift_ok) {
                Term* body_shift = simplify_chc_term(th_, substitute_terms_map(th_, good_prop, shift_repl));
                push_cand(th_.true_term(), body_shift);
                // Prioritize RangeGuards whose base pointer actually occurs in `idx0`!
                for (const RangeGuard& rg : meta.range_guards) {
                    if (rg.base && rg.base->is_variable() && term_contains_var(idx0, rg.base->as_var())) {
                        if (Term* gq = subst_rg(rg)) push_cand(gq, body_shift);
                    }
                }
                for (const RangeGuard& rg : meta.range_guards) {
                    if (!(rg.base && rg.base->is_variable() && term_contains_var(idx0, rg.base->as_var()))) {
                        if (Term* gq = subst_rg(rg)) push_cand(gq, body_shift);
                    }
                }
                // Scalar-conditioned RangeGuards in Family B (e.g. `flag != 0 /\ L <= q < L + K => a[q] = b[q+d]`)!
                std::vector<Term*> qfree_side;
                for (Term* sl : side_lits) {
                    if (!sl->is_application()) continue;
                    bool mentions_idx = false;
                    for (const ArrRead& rd : reads) {
                        if (!rd.idx->is_constant() && substitute_terms_map(th_, sl, TermMap{{rd.idx, qv}}) != sl) {
                            mentions_idx = true;
                            break;
                        }
                    }
                    if (!mentions_idx) qfree_side.push_back(sl);
                }
                if (!qfree_side.empty() && qfree_side.size() <= 2) {
                    Term* sc = mk_conj(th_, qfree_side);
                    for (size_t ri = 0; ri < std::min<size_t>(meta.range_guards.size(), 8); ++ri) {
                        if (Term* gq = subst_rg(meta.range_guards[ri])) {
                            push_cand(th_.mk_and(sc, gq), body_shift);
                        }
                    }
                }
            }

            // Reverse coupling (e.g., `array_reverse`, `palindrome`): use pre-analyzed paired reverse sums
            // and direct sum `idx0 + idx1` when two reads share an array or pair!
            for (const PairedArrayRelation& pr : meta.paired_arrays) {
                if (!pr.is_reverse) continue;
                TermMap rev_repl;
                bool matched = false;
                for (const ArrRead& rd : reads) {
                    if (rd.arr == pr.arr1) {
                        rev_repl[rd.sel] = th_.term(th_.get_select_fun(rd.arr->sort()), rd.arr, qv);
                    } else if (rd.arr == pr.arr2) {
                        Term* rev_idx = simplify_chc_term(th_, th_.term(minus_f, pr.offset_or_sum, qv));
                        rev_repl[rd.sel] = th_.term(th_.get_select_fun(rd.arr->sort()), rd.arr, rev_idx);
                        matched = true;
                    }
                }
                if (matched && rev_repl.size() == reads.size()) {
                    Term* body_rev = simplify_chc_term(th_, substitute_terms_map(th_, good_prop, rev_repl));
                    for (const RangeGuard& rg : meta.range_guards) {
                        if (Term* gq = subst_rg(rg)) push_cand(gq, body_rev);
                    }
                }
            }
            if (reads.size() == 2) {
                SMTAffineTerm isum = SMTAffineTerm::from_term(reads[0].idx);
                isum.add(Rational::one(), SMTAffineTerm::from_term(reads[1].idx));
                bool sum_clean = true;
                for (TermVariable* ctr : meta.counters) {
                    for (const auto& se : isum.summands()) {
                        if (se.key == ctr) { sum_clean = false; break; }
                    }
                }
                if (sum_clean) {
                    Term* sum_t = simplify_chc_term(th_, isum.to_term(th_, is));
                    Term* rev_idx = simplify_chc_term(th_, th_.term(minus_f, sum_t, qv));
                    TermMap rev_repl{
                        {reads[0].sel, th_.term(th_.get_select_fun(reads[0].arr->sort()), reads[0].arr, qv)},
                        {reads[1].sel, th_.term(th_.get_select_fun(reads[1].arr->sort()), reads[1].arr, rev_idx)},
                    };
                    Term* body_rev = simplify_chc_term(th_, substitute_terms_map(th_, good_prop, rev_repl));
                    for (const RangeGuard& rg : meta.range_guards) {
                        if (Term* gq = subst_rg(rg)) push_cand(gq, body_rev);
                    }
                }
            }
        }

        // --- Candidate Family C: 2-Variable Universal Abstraction (cross-array pairs) ---
        if (!same_arr_pair) {
            emit_two_var_cands(/*nested_only=*/false);
        }

        // --- Verify candidates soundly (bounded budget) ---
        const size_t max_probes = 48;
        size_t probed = 0;
        bool learned_any = false;

        for (QuantifiedFormula* cq : cand_qs) {
            if (probed++ >= max_probes || is_cancelled()) break;

            auto fit = failed_quant_epoch_[rel_id].find(cq);
            bool inf_known_failed = (fit != failed_quant_epoch_[rel_id].end() && fit->second == rel_epoch_[rel_id]);

            if (!inf_known_failed) {
                // 1. Try direct INF_LEVEL (inductive!) verification first.
                std::vector<uint32_t> failed_in;
                if (verify_quant_candidate(rel_id, INF_LEVEL, cq, &failed_in)) {
                    QuantifiedFormula* min_q = minimize_quant_guard(rel_id, INF_LEVEL, cq);
                    if (add_lemma(rel_id, INF_LEVEL, min_q, true)) {
                        learned_any = true;
                        // Only stop early if our frame now ACTUALLY blocks the target cube!
                        if (is_cube_blocked_in_frame(rel_id, INF_LEVEL, cube_lits)) return true;
                    }
                    continue;
                }

                // 2. If `cq` passed base facts AND self-loops, and failed ONLY on incoming clauses
                //    from predecessor relations, attempt backward quantified transfer!
                if (!failed_in.empty()) {
                    std::unordered_set<uint32_t> vis;
                    if (try_backward_quant_transfer(rel_id, body_lvl, cq, failed_in, vis, 0)) {
                        if (verify_quant_candidate(rel_id, INF_LEVEL, cq)) {
                            QuantifiedFormula* min_q = minimize_quant_guard(rel_id, INF_LEVEL, cq);
                            if (add_lemma(rel_id, INF_LEVEL, min_q, true)) {
                                learned_any = true;
                                if (is_cube_blocked_in_frame(rel_id, INF_LEVEL, cube_lits)) return true;
                            }
                            continue;
                        }
                    }
                }
                failed_quant_epoch_[rel_id][cq] = rel_epoch_[rel_id];
            }

            // 3. Otherwise try relative inductiveness at `body_lvl` (level-bounded quantified lemma).
            if (body_lvl > 0 && learned_lvl != INF_LEVEL &&
                verify_quant_candidate(rel_id, body_lvl, cq)) {
                QuantifiedFormula* min_q = minimize_quant_guard(rel_id, body_lvl, cq);
                if (add_lemma(rel_id, learned_lvl, min_q, true)) {
                    learned_any = true;
                    if (is_cube_blocked_in_frame(rel_id, learned_lvl, cube_lits)) return true;
                }
            }
        }
        return learned_any;
    }

    // =========================================================================
    // PDR POB Queue Processing, MIC Generalization & Counterexample Builder
    // =========================================================================

    uint32_t add_pob(uint32_t rel_id,
                     uint32_t level,
                     uint32_t depth,
                     Term* cube,
                     uint32_t parent_pob,
                     uint32_t via_clause,
                     size_t via_slot = 0) {
        uint32_t id = static_cast<uint32_t>(pobs_.size());
        pobs_.push_back(PobNode{id, rel_id, level, depth, cube, parent_pob, via_clause, via_slot,
                                UINT32_MAX, 0, false});
        return id;
    }

    uint32_t add_reach_node(uint32_t rel_id,
                            uint32_t clause_id,
                            Term* fact_cube,
                            std::vector<uint32_t> children) {
        if (!fact_cube || fact_cube == th_.false_term()) return UINT32_MAX;
        fact_cube = simplify_chc_term(th_, fact_cube);
        // Deduplicate identical reachable fact cubes on the same relation
        for (uint32_t rid : reach_by_rel_[rel_id]) {
            if (reach_nodes_[rid].fact_cube == fact_cube) return rid;
        }
        uint32_t id = static_cast<uint32_t>(reach_nodes_.size());
        reach_nodes_.push_back(ReachNode{id, rel_id, clause_id, fact_cube, std::move(children)});
        reach_by_rel_[rel_id].push_back(id);
        return id;
    }

    // Check if an existing ReachNode of `rel_id` covers `args` under `sat_worker`'s active SAT model.
    uint32_t find_matching_reach(uint32_t rel_id,
                                 std::span<Term* const> args,
                                 ChcWorkerSolver& sat_worker) const {
        const auto& rlist = reach_by_rel_[rel_id];
        if (rlist.empty()) return UINT32_MAX;
        const auto& params = prob_.rels[rel_id].canonical_params;
        size_t checked = 0;
        for (size_t i = rlist.size(); i-- > 0 && checked < 32; ++checked) {
            const ReachNode& rn = reach_nodes_[rlist[i]];
            if (!rn.fact_cube || rn.fact_cube == th_.true_term()) return rn.id;
            Term* inst = subst_rel_params(th_, params, args, rn.fact_cube);
            Term* ev = sat_worker.eval(inst);
            if (ev == th_.true_term()) return rn.id;
        }
        return UINT32_MAX;
    }

    // Forward-project a sound reachable under-approximation cube onto `c.head` canonical params
    // from an active SAT model of clause `c` + matching child `ReachNode`s using MBP!
    Term* project_head_reach_mbp(const HornClause& c,
                                 const std::vector<uint32_t>& slot_reach_ids,
                                 ChcWorkerSolver& sat_worker) const {
        if (!c.head.has_value()) return th_.true_term();
        const RelApp& h = *c.head;
        const auto& hparams = prob_.rels[h.rel_id].canonical_params;
        if (hparams.empty()) return th_.true_term();

        std::vector<Term*> pforms;
        Term* cc = clause_constraint(c);
        if (cc && cc != th_.true_term()) pforms.push_back(cc);
        for (size_t j = 0; j < c.body.size() && j < slot_reach_ids.size(); ++j) {
            uint32_t rn_id = slot_reach_ids[j];
            if (rn_id == UINT32_MAX) continue;
            Term* rc = reach_nodes_[rn_id].fact_cube;
            if (rc && rc != th_.true_term()) {
                const auto& bp = prob_.rels[c.body[j].rel_id].canonical_params;
                pforms.push_back(subst_rel_params(th_, bp, c.body[j].args, rc));
            }
        }
        std::unordered_map<TermVariable*, Term*> hparam_to_arg;
        for (size_t i = 0; i < hparams.size() && i < h.args.size(); ++i) {
            pforms.push_back(th_.mk_eq(hparams[i], h.args[i]));
            hparam_to_arg[hparams[i]] = h.args[i];
        }
        std::unordered_set<TermVariable*> keep_set(hparams.begin(), hparams.end());
        std::unordered_set<TermVariable*> elim_seen;
        std::vector<Term*> elim_terms;
        for (Term* pf : pforms) {
            for (TermVariable* fv : pf->free_vars()) {
                if (!keep_set.count(fv) && elim_seen.insert(fv).second) elim_terms.push_back(fv);
            }
        }
        mbp::EvalFn eval_fn = [&](Term* t) -> Term* {
            if (!t) return th_.false_term();
            Term* mapped = substitute_term(th_, t, hparam_to_arg);
            Term* ev = sat_worker.eval(mapped);
            return ev ? ev : mapped;
        };
        try {
            Term* proj = mbp::generalize_model(th_, eval_fn, pforms, elim_terms,
                                               mbp::GenMode::PROJ_LOCAL, 8);
            if (proj && proj != th_.false_term() && !term_has_leaked_aux_symbol(proj)) {
                bool pure = true;
                for (TermVariable* fv : proj->free_vars()) {
                    if (!keep_set.count(fv)) { pure = false; break; }
                }
                if (pure) return simplify_chc_term(th_, proj);
            }
        } catch (const std::exception&) {
        }

        // Concrete ground fallback over `hparams`
        std::vector<Term*> eqs;
        for (size_t i = 0; i < hparams.size() && i < h.args.size(); ++i) {
            Term* mv = sat_worker.eval(h.args[i]);
            if (!mv || !is_clean_ground_val(mv)) continue;
            if (hparams[i]->sort()->is_bool_sort()) {
                eqs.push_back(mv == th_.true_term() ? static_cast<Term*>(hparams[i])
                                                    : th_.mk_not(hparams[i]));
            } else {
                eqs.push_back(th_.mk_eq(hparams[i], mv));
            }
        }
        return simplify_chc_term(th_, mk_conj(th_, eqs));
    }

    // Check if ALL body slots of `c` can jointly satisfy `c` (+ optional `head_cube`) using
    // already-proven ReachNodes (Must-summaries), returning the matching slot ReachNode IDs
    // and optionally a forward-projected head ReachNode fact cube.
    bool try_match_joint_reach(const HornClause& c,
                               Term* head_cube,
                               std::vector<uint32_t>& out_slot_rns,
                               Term** out_head_fact) const {
        out_slot_rns.clear();
        if (out_head_fact) *out_head_fact = nullptr;
        if (c.body.empty()) return false;
        for (const RelApp& b : c.body) {
            if (reach_by_rel_[b.rel_id].empty()) return false;
        }

        ChcWorkerSolver w(th_, worker_mode(), 0, timeout_, cfg_.sat_solver);
        Term* cc = clause_constraint(c);
        if (cc == th_.false_term()) return false;
        if (cc && cc != th_.true_term()) w.assert_formula(cc);
        if (head_cube && head_cube != th_.true_term() && c.head.has_value()) {
            const auto& hp = prob_.rels[c.head->rel_id].canonical_params;
            w.assert_formula(subst_rel_params(th_, hp, c.head->args, head_cube));
        }

        std::vector<std::vector<std::pair<uint32_t, Term*>>> slot_cands(c.body.size());
        for (size_t bi = 0; bi < c.body.size(); ++bi) {
            uint32_t br = c.body[bi].rel_id;
            const auto& rlist = reach_by_rel_[br];
            const auto& bp = prob_.rels[br].canonical_params;
            std::vector<Term*> disjs;
            bool has_true = false;
            size_t taken = 0;
            for (size_t i = rlist.size(); i-- > 0 && taken < 8; ++taken) {
                const ReachNode& rn = reach_nodes_[rlist[i]];
                Term* inst = (!rn.fact_cube || rn.fact_cube == th_.true_term())
                                 ? static_cast<Term*>(th_.true_term())
                                 : subst_rel_params(th_, bp, c.body[bi].args, rn.fact_cube);
                slot_cands[bi].emplace_back(rn.id, inst);
                if (inst == th_.true_term()) {
                    has_true = true;
                    break;
                }
                disjs.push_back(inst);
            }
            if (!has_true && !disjs.empty()) {
                w.assert_formula(mk_disj(th_, disjs));
            }
        }

        if (w.check_sat() != LBool::SAT) return false;

        out_slot_rns.assign(c.body.size(), UINT32_MAX);
        for (size_t bi = 0; bi < c.body.size(); ++bi) {
            for (const auto& [rid, inst] : slot_cands[bi]) {
                if (inst == th_.true_term() || w.eval(inst) == th_.true_term()) {
                    out_slot_rns[bi] = rid;
                    break;
                }
            }
            if (out_slot_rns[bi] == UINT32_MAX) return false;
        }
        if (out_head_fact && c.head.has_value()) {
            *out_head_fact = project_head_reach_mbp(c, out_slot_rns, w);
        }
        return true;
    }

    // Build and verify a general tree/DAG ChcCounterexample from a query clause and proven ReachNodes!
    bool build_tree_cex_from_reach(uint32_t query_cid,
                                   const std::vector<uint32_t>& slot_reach_ids,
                                   ChcCounterexample& out_cex) const {
        const HornClause& qc = prob_.clauses[query_cid];
        if (!qc.is_query() || slot_reach_ids.size() != qc.body.size()) return false;
        for (uint32_t rid : slot_reach_ids) {
            if (rid >= reach_nodes_.size()) return false;
        }

        ChcCounterexample cex;
        cex.valid = true;
        std::unordered_map<uint32_t, uint32_t> rn_to_cex;
        std::unordered_set<uint32_t> active;

        std::function<uint32_t(uint32_t)> build_rec = [&](uint32_t rid) -> uint32_t {
            if (auto it = rn_to_cex.find(rid); it != rn_to_cex.end()) return it->second;
            if (rid >= reach_nodes_.size() || !active.insert(rid).second) return UINT32_MAX;
            const ReachNode& rn = reach_nodes_[rid];
            std::vector<uint32_t> child_ids;
            child_ids.reserve(rn.children.size());
            for (uint32_t cr : rn.children) {
                uint32_t cid = build_rec(cr);
                if (cid == UINT32_MAX) return UINT32_MAX;
                child_ids.push_back(cid);
            }
            active.erase(rid);
            uint32_t nid = static_cast<uint32_t>(cex.nodes.size());
            cex.nodes.push_back(CexNode{nid, rn.clause_id, std::nullopt, std::move(child_ids), {}});
            rn_to_cex[rid] = nid;
            return nid;
        };

        std::vector<uint32_t> q_children;
        q_children.reserve(slot_reach_ids.size());
        for (uint32_t rid : slot_reach_ids) {
            uint32_t nid = build_rec(rid);
            if (nid == UINT32_MAX) return false;
            q_children.push_back(nid);
        }
        uint32_t root_id = static_cast<uint32_t>(cex.nodes.size());
        cex.nodes.push_back(CexNode{root_id, query_cid, std::nullopt, std::move(q_children), {}});
        cex.root = root_id;

        std::string verr;
        if (ChcVerifier::verify_counterexample(prob_, cex, verr, timeout_, cfg_.sat_solver, &cex)) {
            out_cex = std::move(cex);
            return true;
        }
        return false;
    }

    // Check if any query clause is now directly refutable using the latest ReachNode `rn_id`!
    bool try_close_query_with_reach(uint32_t rel_id, uint32_t rn_id, ChcCounterexample& out_cex) const {
        for (uint32_t qcid : query_clauses_) {
            const HornClause& qc = prob_.clauses[qcid];
            if (qc.body.size() == 1 && qc.body[0].rel_id == rel_id) {
                if (build_tree_cex_from_reach(qcid, {rn_id}, out_cex)) return true;
            }
        }
        return false;
    }

    // Build and verify a ChcCounterexample from a POB chain that reached a fact clause `fact_cid`.
    bool build_and_verify_linear_cex(uint32_t pob_id,
                                     uint32_t fact_cid,
                                     ChcCounterexample& out_cex) const {
        // Walk parent links from `pob_id` up to the query clause.
        std::vector<uint32_t> clause_chain;
        clause_chain.push_back(fact_cid);
        uint32_t cur = pob_id;
        std::unordered_set<uint32_t> vis;
        while (cur != UINT32_MAX && vis.insert(cur).second) {
            const PobNode& pn = pobs_[cur];
            if (pn.via_clause == UINT32_MAX) break;
            clause_chain.push_back(pn.via_clause);
            cur = pn.parent_pob;
        }
        if (clause_chain.empty() || !prob_.clauses[clause_chain.back()].is_query()) return false;

        // Check every clause in the chain has body.size() <= 1 (linear derivation)
        for (size_t i = 0; i < clause_chain.size(); ++i) {
            const HornClause& c = prob_.clauses[clause_chain[i]];
            if (i == 0 && !c.body.empty()) return false;
            if (i > 0 && c.body.size() != 1) return false;
        }

        ChcCounterexample cex;
        cex.valid = true;
        for (size_t i = 0; i < clause_chain.size(); ++i) {
            CexNode node;
            node.id = static_cast<uint32_t>(i);
            node.clause_id = clause_chain[i];
            if (i > 0) node.children.push_back(static_cast<uint32_t>(i - 1));
            cex.nodes.push_back(std::move(node));
        }
        cex.root = static_cast<uint32_t>(cex.nodes.size() - 1);

        std::string verr;
        if (ChcVerifier::verify_counterexample(prob_, cex, verr, timeout_, cfg_.sat_solver, &cex)) {
            out_cex = std::move(cex);
            return true;
        }
        return false;
    }

    // Shrink `cube_lits` using UNSAT core + Minimal Inductive Clause (MIC) literal dropping.
    std::vector<Term*> generalize_ground_cube(uint32_t rel_id,
                                              uint32_t body_lvl,
                                              std::vector<Term*> cube_lits,
                                              const std::vector<size_t>& initial_core) const {
        if (cube_lits.empty()) return cube_lits;

        // 1. Restrict to initial UNSAT core
        if (!initial_core.empty() && initial_core.size() < cube_lits.size()) {
            std::vector<Term*> shrunk;
            shrunk.reserve(initial_core.size());
            for (size_t idx : initial_core) {
                if (idx < cube_lits.size()) shrunk.push_back(cube_lits[idx]);
            }
            if (!shrunk.empty()) cube_lits.swap(shrunk);
        }

        // 2. Sort so non-select / constant-pinning literals are attempted to be dropped FIRST
        std::stable_sort(cube_lits.begin(), cube_lits.end(), [](Term* a, Term* b) {
            bool sa = term_contains_array(a);
            bool sb = term_contains_array(b);
            if (sa != sb) return !sa; // non-array literals first (drop irrelevant scalar pins)
            return false;
        });

        // 3. MIC: greedily drop any literal while keeping `F[body_lvl] /\ !cube /\ T /\ cube'` UNSAT
        const size_t max_mic_attempts = 24;
        size_t attempts = 0;
        for (size_t i = 0; i < cube_lits.size() && attempts < max_mic_attempts;) {
            if (is_cancelled()) break;
            if (cube_lits.size() <= 1) break;
            ++attempts;

            std::vector<Term*> trial;
            trial.reserve(cube_lits.size() - 1);
            for (size_t j = 0; j < cube_lits.size(); ++j) {
                if (j != i) trial.push_back(cube_lits[j]);
            }
            std::vector<size_t> tcore;
            uint32_t unused_cid = UINT32_MAX;
            if (check_rel_transition(rel_id, body_lvl, trial, true, tcore, unused_cid) == LBool::UNSAT) {
                if (!tcore.empty() && tcore.size() < trial.size()) {
                    std::vector<Term*> tighter;
                    for (size_t k : tcore) {
                        if (k < trial.size()) tighter.push_back(trial[k]);
                    }
                    if (!tighter.empty()) trial.swap(tighter);
                }
                cube_lits.swap(trial);
            } else {
                ++i;
            }
        }
        return cube_lits;
    }

    LBool process_pobs(uint32_t frontier_level, uint32_t root_pob, QuantArrayResult& res) {
        std::priority_queue<uint32_t, std::vector<uint32_t>, PobOrder> pq(PobOrder{&pobs_});
        pq.push(root_pob);

        uint32_t popped = 0;
        while (!pq.empty()) {
            if (is_cancelled() || ++popped > cfg_.max_pobs) return LBool::UNKNOWN;

            uint32_t pid = pq.top();
            pq.pop();
            if (pobs_[pid].closed) continue;

            uint32_t rel_id = pobs_[pid].rel_id;
            uint32_t lvl = pobs_[pid].level;
            Term* cube = pobs_[pid].cube;

            std::vector<Term*> cube_lits;
            if (cube && cube != th_.true_term()) flatten_conjunction(cube, cube_lits);

            // Already blocked in F[lvl](rel_id)?
            if (lvl > 0 && is_cube_blocked_in_frame(rel_id, lvl, cube_lits)) {
                pobs_[pid].closed = true;
                continue;
            }

            // Early speculative Quic3 generalization (soundness-verified at INF_LEVEL!):
            // Re-attempt whenever new quantified lemmas have been learned since last attempt on `cube`
            // (enables multi-phase copy/init-sum cascades such as copy2..9 and copyInitSum2..3).
            if (cfg_.use_quant_gen && !metas_[rel_id].arr_params.empty() && cube &&
                term_contains_array(cube)) {
                auto it = spec_tried_epoch_[rel_id].find(cube);
                if (it == spec_tried_epoch_[rel_id].end() || it->second < quant_learned_) {
                    spec_tried_epoch_[rel_id][cube] = quant_learned_;
                    if (try_generalize_quantified(rel_id, INF_LEVEL, INF_LEVEL, cube_lits)) {
                        spec_tried_epoch_[rel_id][cube] = quant_learned_;
                        if (lvl > 0 && is_cube_blocked_in_frame(rel_id, lvl, cube_lits)) {
                            pobs_[pid].closed = true;
                            continue;
                        }
                    }
                }
            }

            // Check if reachable from F[lvl - 1] (or facts only if lvl == 1)
            uint32_t body_lvl = (lvl <= 1) ? 0u : (lvl - 1u);
            std::vector<size_t> core;
            uint32_t sat_cid = UINT32_MAX;
            ActiveModelLease sat_lease;
            LBool tr = check_rel_transition(rel_id, body_lvl, cube_lits, /*use_self_inductive=*/(body_lvl > 0),
                                            core, sat_cid, &sat_lease);

            if (tr == LBool::UNKNOWN) return LBool::UNKNOWN;

            if (tr == LBool::UNSAT) {
                // Blocked! Generalize ground cube via core + MIC.
                std::vector<Term*> gen_cube = generalize_ground_cube(rel_id, body_lvl, cube_lits, core);

                // Push learned level up as far as possible (check INF_LEVEL immediately!).
                uint32_t learned_lvl = (lvl == 0) ? 1u : lvl;
                std::vector<size_t> inf_core;
                uint32_t unused_cid = UINT32_MAX;
                if (check_rel_transition(rel_id, INF_LEVEL, gen_cube, true, inf_core, unused_cid) == LBool::UNSAT) {
                    learned_lvl = INF_LEVEL;
                } else {
                    while (learned_lvl < frontier_level) {
                        std::vector<size_t> nc;
                        if (check_rel_transition(rel_id, learned_lvl, gen_cube, true, nc, unused_cid) == LBool::UNSAT) {
                            ++learned_lvl;
                        } else {
                            break;
                        }
                    }
                }

                Term* ground_lemma = negate_cube_to_lemma(th_, gen_cube);
                add_lemma(rel_id, learned_lvl, ground_lemma, false);

                // Quic3-style Quantified Lemma Generalization when `gen_cube` mentions array selects!
                try_generalize_quantified(rel_id, body_lvl, learned_lvl, gen_cube);

                pobs_[pid].closed = true;
                continue;
            }

            // SAT: a defining clause `sat_cid` can reach `cube`!
            const HornClause& sc = prob_.clauses[sat_cid];
            if (sc.is_fact()) {
                // Reached a base fact clause! Record ReachNode AND check direct CEX!
                Term* rfact = project_head_reach_mbp(sc, {}, *sat_lease);
                sat_lease.release();
                uint32_t rn_id = add_reach_node(rel_id, sat_cid, rfact, {});
                ChcCounterexample cex;
                if (build_and_verify_linear_cex(pid, sat_cid, cex) ||
                    (rn_id != UINT32_MAX && try_close_query_with_reach(rel_id, rn_id, cex))) {
                    res.status = LBool::UNSAT;
                    res.cex = std::move(cex);
                    return LBool::UNSAT;
                }
                // Nonlinear branch: record ReachNode on this POB so parent can proceed to sibling slots!
                if (rn_id != UINT32_MAX) {
                    pobs_[pid].reach_node = rn_id;
                    pobs_[pid].closed = true;
                    continue;
                }
                return LBool::UNKNOWN;
            }

            if (lvl <= 1) {
                sat_lease.release();
                return LBool::UNKNOWN;
            }

            // Check which body slots of `sc` ALREADY match proven ReachNodes!
            std::vector<uint32_t> slot_rns(sc.body.size(), UINT32_MAX);
            bool all_slots_reached = true;
            for (size_t bi = 0; bi < sc.body.size(); ++bi) {
                slot_rns[bi] = find_matching_reach(sc.body[bi].rel_id, sc.body[bi].args, *sat_lease);
                if (slot_rns[bi] == UINT32_MAX) all_slots_reached = false;
            }
            if (all_slots_reached) {
                // Every body slot of `sc` is proven reachable -> derive ReachNode for `rel_id`!
                Term* rfact = project_head_reach_mbp(sc, slot_rns, *sat_lease);
                sat_lease.release();
                uint32_t rn_id = add_reach_node(rel_id, sat_cid, rfact, slot_rns);
                if (rn_id != UINT32_MAX) {
                    ChcCounterexample cex;
                    if (try_close_query_with_reach(rel_id, rn_id, cex)) {
                        res.status = LBool::UNSAT;
                        res.cex = std::move(cex);
                        return LBool::UNSAT;
                    }
                    pobs_[pid].reach_node = rn_id;
                    pobs_[pid].closed = true;
                    continue;
                }
                return LBool::UNKNOWN;
            } else {
                // Even if `sat_lease`'s arbitrary F[body_lvl] model missed existing ReachNodes,
                // check if ALL body slots of `sc` can jointly satisfy `sc /\ cube` using ReachNodes!
                std::vector<uint32_t> joint_rns;
                Term* joint_rfact = nullptr;
                if (try_match_joint_reach(sc, cube, joint_rns, &joint_rfact)) {
                    sat_lease.release();
                    uint32_t rn_id = add_reach_node(rel_id, sat_cid, joint_rfact, joint_rns);
                    if (rn_id != UINT32_MAX) {
                        ChcCounterexample cex;
                        if (try_close_query_with_reach(rel_id, rn_id, cex)) {
                            res.status = LBool::UNSAT;
                            res.cex = std::move(cex);
                            return LBool::UNSAT;
                        }
                        pobs_[pid].reach_node = rn_id;
                        pobs_[pid].closed = true;
                        continue;
                    }
                }
            }

            // Pick an unreached body slot (for nonlinear clauses, cycle cleanly across unreached slots
            // and constrain already-reached sibling slots with their tight ReachNode Must-summaries!).
            std::vector<size_t> unreached_slots;
            for (size_t bi = 0; bi < sc.body.size(); ++bi) {
                if (slot_rns[bi] == UINT32_MAX) unreached_slots.push_back(bi);
            }
            size_t chosen_slot = unreached_slots[pobs_[pid].expand_count % unreached_slots.size()];
            Term* pred_cube = project_predecessor_mbp(sc, chosen_slot, body_lvl, cube, *sat_lease, &slot_rns);

            auto is_dup_pob = [&](size_t sbi, Term* pc) -> int {
                uint32_t crel = sc.body[sbi].rel_id;
                uint32_t clvl = lvl - 1;
                for (const PobNode& ex : pobs_) {
                    if (ex.rel_id == crel && ex.level == clvl && ex.cube == pc) {
                        if (!ex.closed) return 1; // Already open in current queue
                        if (ex.reach_node != UINT32_MAX) return 2; // Already explored as reachable
                    }
                }
                return 0;
            };
            int dup_kind = (!pred_cube || pred_cube == th_.false_term()) ? 2 : is_dup_pob(chosen_slot, pred_cube);
            if (dup_kind != 0) {
                bool found_alt = false;
                for (size_t alt_bi : unreached_slots) {
                    if (alt_bi == chosen_slot) continue;
                    Term* alt_pc = project_predecessor_mbp(sc, alt_bi, body_lvl, cube, *sat_lease, &slot_rns);
                    if (alt_pc && alt_pc != th_.false_term() && is_dup_pob(alt_bi, alt_pc) == 0) {
                        chosen_slot = alt_bi;
                        pred_cube = alt_pc;
                        found_alt = true;
                        break;
                    }
                }
                if (!found_alt) {
                    sat_lease.release();
                    if (dup_kind == 1 && ++pobs_[pid].expand_count <= 24) {
                        // Wait for already-queued lower-level child POB to resolve first
                        pq.push(pid);
                        continue;
                    }
                    return LBool::UNKNOWN;
                }
            }
            sat_lease.release();
            ++pobs_[pid].expand_count;

            uint32_t child_rel = sc.body[chosen_slot].rel_id;
            uint32_t child_lvl = lvl - 1;
            uint32_t child_id = add_pob(child_rel, child_lvl, pobs_[pid].depth + 1,
                                        pred_cube, pid, sat_cid, chosen_slot);
            // Re-enqueue parent POB (to re-check once child is blocked or reached) AND child POB.
            pq.push(pid);
            pq.push(child_id);
        }
        return LBool::SAT;
    }

    // Push lemmas from frame `k` to `k + 1` (for `k = 1..max_lvl`) and return the first `k`
    // where ALL lemmas of ALL relations at level `k` also hold at level `k + 1` (inductive!).
    uint32_t propagate_and_find_inductive_level(uint32_t max_lvl) {
        for (uint32_t k = 1; k <= max_lvl; ++k) {
            if (is_cancelled()) return 0;
            bool all_pushed = true;

            for (uint32_t r = 0; r < num_rels_; ++r) {
                for (LemmaRec& lr : lemmas_[r]) {
                    if (lr.max_level != k) continue;
                    bool pushed = false;
                    if (lr.is_quant && strip_annotations(lr.formula)->is_quantified()) {
                        auto* qf = strip_annotations(lr.formula)->as_quant();
                        if (verify_quant_candidate(r, k, qf)) {
                            lr.max_level = k + 1;
                            pushed = true;
                        }
                    } else {
                        std::vector<Term*> neg_cube;
                        negate_lemma_to_cube(th_, lr.formula, neg_cube);
                        std::vector<size_t> core;
                        uint32_t unused_cid = UINT32_MAX;
                        if (check_rel_transition(r, k, neg_cube, true, core, unused_cid) == LBool::UNSAT) {
                            lr.max_level = k + 1;
                            pushed = true;
                        }
                    }
                    if (!pushed) all_pushed = false;
                }
            }
            if (all_pushed) return k;
        }
        return 0;
    }

    ChcSolution build_solution_at_level(uint32_t ind_lvl) const {
        ChcSolution sol;
        for (uint32_t r = 0; r < num_rels_; ++r) {
            std::vector<Term*> parts;
            for (const LemmaRec& lr : lemmas_[r]) {
                if (lr.max_level == INF_LEVEL || lr.max_level >= ind_lvl) {
                    parts.push_back(lr.formula);
                }
            }
            Term* body = parts.empty() ? static_cast<Term*>(th_.true_term())
                                       : simplify_chc_term(th_, mk_conj(th_, parts));
            sol.set(r, prob_.rels[r].fn, prob_.rels[r].canonical_params, body);
        }
        return sol;
    }

    const ChcProblem& prob_;
    Theory& th_;
    QuantArrayConfig cfg_;
    const TimeoutHandler* timeout_ = nullptr;
    uint32_t num_rels_ = 0;
    bool pure_bv_ = false;

    std::vector<std::vector<uint32_t>> head_clauses_;
    std::vector<std::vector<uint32_t>> succ_rels_;
    std::vector<uint32_t> query_clauses_;
    std::vector<Term*> simp_constraints_;
    std::vector<RelArrayMeta> metas_;

    std::vector<std::vector<LemmaRec>> lemmas_;
    std::vector<std::unordered_map<Term*, size_t, TermPtrHash, TermPtrEq>> lemma_idx_;
    std::vector<std::vector<ArraySample>> samples_;
    std::vector<std::unordered_map<Term*, uint32_t, TermPtrHash, TermPtrEq>> spec_tried_epoch_;
    std::vector<uint32_t> rel_epoch_;
    std::vector<std::unordered_map<Term*, uint32_t, TermPtrHash, TermPtrEq>> failed_ground_epoch_;
    std::vector<std::unordered_map<Term*, uint32_t, TermPtrHash, TermPtrEq>> failed_quant_epoch_;
    uint32_t global_epoch_ = 1;
    std::vector<std::vector<uint32_t>> reach_by_rel_;
    std::vector<ReachNode> reach_nodes_;
    std::unordered_map<Sort*, TermVariable*> canon_qvars_;
    std::unordered_map<Sort*, std::pair<TermVariable*, TermVariable*>> canon_qvar_pairs_;
    mutable std::unordered_map<Sort*, std::vector<TermVariable*>> canon_skvars_;
    std::vector<PobNode> pobs_;
    mutable std::vector<CachedFrameSolver> frame_solvers_;
    mutable std::vector<CachedClauseSolver> clause_solvers_;

    uint32_t ground_learned_ = 0;
    uint32_t quant_learned_ = 0;
};

} // namespace

QuantArrayResult ChcQuantArray::solve(const ChcProblem& prob,
                                      const QuantArrayConfig& cfg,
                                      const TimeoutHandler* timeout) {
    QuantArrayEngine engine(prob, cfg, timeout);
    return engine.run();
}

} // namespace helix::chc
