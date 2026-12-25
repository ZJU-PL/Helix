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

// Collect all `select` and `store` index terms appearing in `root`.
void collect_index_terms(Term* root, std::vector<Term*>& out, TermSet& seen) {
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
                Term* idx = strip_annotations(app->param(1));
                if (idx && seen.insert(idx).second) out.push_back(idx);
            }
            for (Term* p : app->parameters()) stk.push_back(p);
        } else if (t->is_let()) {
            for (Term* v : t->as_let()->values()) stk.push_back(v);
            stk.push_back(t->as_let()->subterm());
        }
    }
}

void collect_quant_select_idx_pats(Term* body, TermVariable* qv, std::vector<Term*>& out) {
    TermSet vis, seen;
    std::vector<Term*> stk{body};
    while (!stk.empty()) {
        Term* t = strip_annotations(stk.back());
        stk.pop_back();
        if (!t || !vis.insert(t).second) continue;
        if (t->is_quantified()) continue;
        if (t->is_application()) {
            auto* app = t->as_app();
            if (app->function()->name() == smtlib::SELECT && app->num_params() == 2) {
                Term* idx = strip_annotations(app->param(1));
                if (idx && term_contains_var(idx, qv) && seen.insert(idx).second) {
                    out.push_back(idx);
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
    std::vector<TermVariable*> counters;   // Loop counters changing in self-loops
    std::vector<TermVariable*> base_ptrs;  // Base pointers used in `(+ base counter)`
    std::vector<TermVariable*> bounds;     // Upper/lower bound params compared against counters
    std::vector<int64_t> strides;          // Strides detected in `(+ base (* s counter))`
    std::vector<RangeGuard> range_guards;  // Candidate range guards for quantified generalization
    std::vector<PairedArrayRelation> paired_arrays;
    // Incoming inter-relation parameter mapping: from predecessor relation clause ->
    // map of (head_param -> body_param_expr) and loop-exit equalities/inequalities.
    struct IncomingMap {
        uint32_t clause_id = 0;
        uint32_t body_rel = 0;
        std::unordered_map<TermVariable*, Term*> head_to_body_arg;
        std::vector<std::pair<TermVariable*, TermVariable*>> exit_bound_pairs; // (body_counter, body_bound)
    };
    std::vector<IncomingMap> incoming_maps;
};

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
    return resolve_local_def(th, t, defs, stop_vars, visiting, 0);
}

std::vector<RelArrayMeta> analyze_relations(Theory& th, const ChcProblem& prob) {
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

        std::unordered_map<TermVariable*, std::vector<Term*>> defs;
        extract_guarded_eqs(c.constraint, defs);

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
            // Scan exit comparisons like `(<= bound counter)` in constraint
            std::unordered_set<Term*, TermPtrHash, TermPtrEq> vis;
            std::vector<Term*> stk{c.constraint};
            while (!stk.empty()) {
                Term* t = strip_annotations(stk.back());
                stk.pop_back();
                if (!t || !vis.insert(t).second || !t->is_application()) continue;
                auto* app = t->as_app();
                std::string_view nm = app->function()->name();
                if ((nm == smtlib::LEQ || nm == smtlib::LT || nm == smtlib::GEQ || nm == smtlib::GT ||
                     nm == smtlib::EQUALS) && app->num_params() == 2 &&
                    app->param(0)->sort()->real_sort()->is_int_sort()) {
                    Term* a0 = strip_annotations(app->param(0));
                    Term* a1 = strip_annotations(app->param(1));
                    if (a0->is_variable() && a1->is_variable() &&
                        bvar_to_canon.count(a0->as_var()) && bvar_to_canon.count(a1->as_var())) {
                        TermVariable* c0 = bvar_to_canon[a0->as_var()]->as_var();
                        TermVariable* c1 = bvar_to_canon[a1->as_var()]->as_var();
                        if (c0 != c1) {
                            imap.exit_bound_pairs.emplace_back(c0, c1);
                            imap.exit_bound_pairs.emplace_back(c1, c0);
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

        // 1. Detect counters: head_arg[i] resolves to `body_arg[i] + c` (c != 0)
        for (uint32_t pi : meta.int_params) {
            Term* ha = resolve_local_def(th, c.head->args[pi], defs, body_arg_vars);
            Term* hc = simplify_chc_term(th, substitute_term(th, ha, bvar_to_canon));
            SMTAffineTerm aff = SMTAffineTerm::from_term(hc);
            if (aff.num_summands() == 1 && !aff.constant().is_zero()) {
                for (const auto& se : aff.summands()) {
                    if (se.key == hparams[pi] && se.value == Rational::one()) {
                        push_unique_var(meta.counters, hparams[pi]);
                    }
                }
            }
        }

        // 2. Detect base pointers, strides, and paired-array writes from store/select in constraint.
        struct WriteInfo {
            TermVariable* arr = nullptr;
            Term* idx_canon = nullptr;
        };
        std::vector<WriteInfo> writes;

        TermSet vis;
        std::vector<Term*> stk{c.constraint};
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

                if (idx_c->sort()->real_sort()->is_int_sort()) {
                    SMTAffineTerm iaff = SMTAffineTerm::from_term(idx_c);
                    for (const auto& se : iaff.summands()) {
                        if (!se.key->is_variable()) continue;
                        TermVariable* tv = se.key->as_var();
                        bool is_ctr = std::find(meta.counters.begin(), meta.counters.end(), tv) != meta.counters.end();
                        if (is_ctr && se.value.is_integral()) {
                            int64_t st = 1;
                            BigInt av = se.value.numerator().abs();
                            if (av > BigInt(1) && av <= BigInt(64)) {
                                st = std::stoll(av.to_string());
                                if (std::find(meta.strides.begin(), meta.strides.end(), st) == meta.strides.end()) {
                                    meta.strides.push_back(st);
                                }
                            }
                        } else if (!is_ctr && se.value == Rational::one()) {
                            push_unique_var(meta.base_ptrs, tv);
                        }
                    }
                    if (arr_c->is_variable() && arr_c->sort()->real_sort()->is_array_sort()) {
                        writes.push_back(WriteInfo{arr_c->as_var(), idx_c});
                    }
                }
            } else if ((nm == smtlib::LEQ || nm == smtlib::LT || nm == smtlib::GEQ || nm == smtlib::GT) &&
                       app->num_params() == 2 && app->param(0)->sort()->real_sort()->is_int_sort()) {
                Term* a0 = substitute_term(th, resolve_local_def(th, app->param(0), defs, body_arg_vars), bvar_to_canon);
                Term* a1 = substitute_term(th, resolve_local_def(th, app->param(1), defs, body_arg_vars), bvar_to_canon);
                if (a0->is_variable() && a1->is_variable() && a0 != a1) {
                    bool c0 = std::find(meta.counters.begin(), meta.counters.end(), a0->as_var()) != meta.counters.end();
                    bool c1 = std::find(meta.counters.begin(), meta.counters.end(), a1->as_var()) != meta.counters.end();
                    if (c0 && !c1) push_unique_var(meta.bounds, a1->as_var());
                    if (c1 && !c0) push_unique_var(meta.bounds, a0->as_var());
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
        for (const HornClause& c : prob.clauses) {
            for (const RelApp& b : c.body) {
                if (b.rel_id != r) continue;
                std::unordered_map<TermVariable*, std::vector<Term*>> defs;
                extract_guarded_eqs(c.constraint, defs);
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
                std::vector<Term*> stk{c.constraint};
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
        // Put bounds (`P`/`N`) BEFORE counters (`E`/`G`) so full-range invariants are tested
        // before partial-checked-prefix invariants on checking loops!
        std::vector<TermVariable*> uppers;
        for (TermVariable* b : meta.bounds) uppers.push_back(b);
        for (TermVariable* c : meta.counters) {
            if (std::find(uppers.begin(), uppers.end(), c) == uppers.end()) uppers.push_back(c);
        }
        // Include remaining Int params as fallback bounds (up to 4) if bounds is empty
        if (uppers.size() < 4) {
            for (uint32_t pi : meta.int_params) {
                TermVariable* p = prob.rels[r].canonical_params[pi];
                if (std::find(meta.base_ptrs.begin(), meta.base_ptrs.end(), p) != meta.base_ptrs.end()) continue;
                if (std::find(uppers.begin(), uppers.end(), p) == uppers.end()) {
                    uppers.push_back(p);
                    if (uppers.size() >= 5) break;
                }
            }
        }

        for (TermVariable* base : meta.base_ptrs) {
            for (TermVariable* hi : uppers) {
                if (base == hi) continue;
                Term* hi_end = th.term(plus_f, base, hi);
                add_rg(th.mk_and(th.term(leq_f, base, qv), th.term(lt_f, qv, hi_end)), base, hi, 1);
                for (int64_t st : meta.strides) {
                    if (st <= 1) continue;
                    Term* st_t = th.numeral(st, is);
                    Term* hi_st = th.term(plus_f, base, th.term(mul_f, st_t, hi));
                    Term* mod_eq = th.mk_eq(th.term(mod_f, th.term(minus_f, qv, base), st_t), zero);
                    add_rg(th.mk_and(std::array<Term*, 3>{
                               th.term(leq_f, base, qv), th.term(lt_f, qv, hi_st), mod_eq}),
                           base, hi, st);
                }
            }
        }
        // Priority 2: Direct `[0, hi)` and `[0, hi]` intervals
        for (TermVariable* hi : uppers) {
            add_rg(th.mk_and(th.term(leq_f, zero, qv), th.term(lt_f, qv, hi)), nullptr, hi, 1);
        }
        for (TermVariable* base : meta.base_ptrs) {
            for (TermVariable* hi : uppers) {
                if (base == hi) continue;
                Term* hi_end = th.term(plus_f, base, hi);
                add_rg(th.mk_and(th.term(leq_f, base, qv), th.term(leq_f, qv, hi_end)), base, hi, 1);
            }
        }
        // Priority 3: Tail intervals `[base + ctr, base + bound)` (for decrementing / partial loops)
        for (TermVariable* base : meta.base_ptrs) {
            for (TermVariable* ctr : meta.counters) {
                for (TermVariable* bnd : meta.bounds) {
                    if (ctr == bnd || base == ctr || base == bnd) continue;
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
    bool closed = false;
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
          lemmas_(num_rels_),
          lemma_idx_(num_rels_),
          samples_(num_rels_),
          spec_tried_epoch_(num_rels_),
          reach_by_rel_(num_rels_) {
        for (const HornClause& c : prob_.clauses) {
            if (c.is_query()) query_clauses_.push_back(c.id);
            else head_clauses_[c.head->rel_id].push_back(c.id);
        }
        metas_ = analyze_relations(th_, prob_);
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
                        w.assert_formula(qc.constraint);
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

                    std::unique_ptr<ChcWorkerSolver> sat_worker;
                    std::vector<size_t> unused_core;
                    LBool qr = check_clause_ground(qc, level, {}, false, unused_core, &sat_worker);
                    if (qr == LBool::UNSAT) continue;
                    if (qr == LBool::UNKNOWN) {
                        res.reason_unknown = "smt-unknown";
                        return res;
                    }

                    any_query_sat = true;
                    // For multi-body queries, try each body slot so an unsatisfiable slot can be blocked!
                    bool query_handled = false;
                    for (size_t target_bi = 0; target_bi < qc.body.size(); ++target_bi) {
                        Term* pred_cube = project_predecessor_mbp(qc, target_bi, level, nullptr, *sat_worker);
                        if (!pred_cube || pred_cube == th_.false_term()) continue;
                        uint32_t root_pob = add_pob(qc.body[target_bi].rel_id, level, 1,
                                                    pred_cube, UINT32_MAX, qcid);
                        LBool br = process_pobs(level, root_pob, res);
                        if (br == LBool::UNSAT) {
                            return res; // Verified CEX populated in res!
                        }
                        if (br == LBool::SAT) {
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

    TermVariable* get_canonical_qvar(Sort* s) {
        Sort* rs = s->real_sort();
        if (auto it = canon_qvars_.find(rs); it != canon_qvars_.end()) return it->second;
        TermVariable* qv = th_.create_term_variable("q", rs);
        canon_qvars_[rs] = qv;
        return qv;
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

    // Build sound ground instantiations of a positive universal formula `(forall ((q S)) phi(q))`
    // using `ground_indices` + affine select-pattern matching.
    void instantiate_quant_into(QuantifiedFormula* q,
                                const std::vector<Term*>& ground_indices,
                                std::vector<Term*>& out_insts,
                                TermSet& seen_inst) const {
        if (!q || !q->is_forall() || q->variables().size() != 1) return;
        TermVariable* qv = q->variables()[0];
        Sort* qs = qv->sort()->real_sort();

        std::vector<Term*> cands;
        TermSet seen_c;
        auto push_c = [&](Term* t) {
            if (!t || !t->sort()->real_sort()->equals_sort(qs)) return;
            if (cands.size() >= cfg_.max_inst_per_quant) return;
            if (seen_c.insert(t).second) cands.push_back(t);
        };

        for (Term* gi : ground_indices) push_c(gi);

        if (qs->is_int_sort()) {
            std::vector<Term*> pats;
            collect_quant_select_idx_pats(q->subformula(), qv, pats);
            for (Term* pat : pats) {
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

                for (Term* gi : ground_indices) {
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

        for (Term* cand : cands) {
            std::unordered_map<TermVariable*, Term*> sub{{qv, cand}};
            Term* inst = simplify_chc_term(th_, substitute_term(th_, q->subformula(), sub));
            if (inst && inst != th_.true_term() && seen_inst.insert(inst).second) {
                out_insts.push_back(inst);
            }
        }
    }

    // Perform up to 3 MBQI-style refinement rounds on a SAT model of `worker` to ensure
    // no active body universal quantifier is violated at an uninstantiated index.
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

        LBool st = LBool::SAT;
        for (int round = 0; round < 3 && st == LBool::SAT; ++round) {
            if (is_cancelled()) return LBool::UNKNOWN;
            std::vector<Term*> model_indices;
            TermSet seen_mi;
            auto push_mi = [&](Term* t) {
                if (t && is_clean_ground_val(t) && seen_mi.insert(t).second) {
                    model_indices.push_back(t);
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
            for (QuantifiedFormula* q : active_quants) {
                instantiate_quant_into(q, model_indices, new_insts, seen_inst);
            }
            if (new_insts.empty()) break;
            for (Term* ni : new_insts) worker.assert_formula(ni);
            st = worker_assumps.empty() ? worker.check_sat()
                                        : worker.check_sat_assuming_worker(worker_assumps);
        }
        return st;
    }

    // Check if a ground `cube_lits` (over `c.head` params, or empty for query) is reachable
    // via clause `c` from body frame `body_lvl`.
    LBool check_clause_ground(const HornClause& c,
                              uint32_t body_lvl,
                              std::span<Term* const> cube_lits,
                              bool use_self_inductive,
                              std::vector<size_t>& out_core,
                              std::unique_ptr<ChcWorkerSolver>* out_sat_worker = nullptr) const {
        out_core.clear();
        if (body_lvl == 0 && !c.body.empty()) return LBool::UNSAT;

        std::vector<Term*> ground_body;
        std::vector<QuantifiedFormula*> active_quants;
        if (c.constraint && c.constraint != th_.true_term()) {
            ground_body.push_back(c.constraint);
        }
        Term* self_neg_lemma = (use_self_inductive && c.head.has_value() && !cube_lits.empty())
                                   ? negate_cube_to_lemma(th_, cube_lits)
                                   : nullptr;

        for (const RelApp& b : c.body) {
            std::vector<Term*> bg;
            std::vector<QuantifiedFormula*> bq;
            collect_active_lemmas(b.rel_id, body_lvl, bg, bq);
            const auto& bp = prob_.rels[b.rel_id].canonical_params;
            for (Term* g : bg) {
                Term* sg = simplify_chc_term(th_, subst_rel_params(th_, bp, b.args, g));
                if (sg == th_.false_term()) return LBool::UNSAT;
                if (sg != th_.true_term()) ground_body.push_back(sg);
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
                if (sn != th_.true_term()) ground_body.push_back(sn);
            }
        }

        // Substitute head cube literals
        std::vector<Term*> head_lits;
        head_lits.reserve(cube_lits.size());
        if (c.head.has_value()) {
            const auto& hp = prob_.rels[c.head->rel_id].canonical_params;
            for (Term* l : cube_lits) {
                head_lits.push_back(simplify_chc_term(th_, subst_rel_params(th_, hp, c.head->args, l)));
            }
        }

        // Collect ground index terms for Quic3 instantiation
        std::vector<Term*> g_indices;
        TermSet seen_idx;
        for (Term* g : ground_body) collect_index_terms(g, g_indices, seen_idx);
        for (Term* hl : head_lits) collect_index_terms(hl, g_indices, seen_idx);

        std::vector<Term*> insts;
        TermSet seen_inst;
        for (QuantifiedFormula* q : active_quants) {
            instantiate_quant_into(q, g_indices, insts, seen_inst);
        }

        auto worker = std::make_unique<ChcWorkerSolver>(th_, worker_mode(), 0, timeout_, cfg_.sat_solver);
        for (Term* g : ground_body) worker->assert_formula(g);
        for (Term* inst : insts) worker->assert_formula(inst);

        std::vector<Term*> all_for_size = ground_body;
        for (Term* hl : head_lits) all_for_size.push_back(hl);
        std::vector<Term*> size_axioms;
        ChcVerifier::collect_dt_size_axioms(th_, all_for_size, size_axioms);
        for (Term* ax : size_axioms) worker->assert_formula(ax);

        // Guard each head cube literal with an assumption activation literal for UNSAT core extraction!
        std::vector<Term*> w_assumps;
        std::unordered_map<Term*, size_t, TermPtrHash, TermPtrEq> act_to_idx;
        w_assumps.reserve(head_lits.size());
        Theory& wth = worker->worker_theory();
        for (size_t i = 0; i < head_lits.size(); ++i) {
            if (head_lits[i] == th_.false_term()) {
                out_core.push_back(i);
                return LBool::UNSAT;
            }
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
            st = refine_quant_sat_model(*worker, active_quants, g_indices, w_assumps, seen_inst);
        }

        if (st == LBool::UNSAT) {
            if (!w_assumps.empty()) {
                for (Term* ua : worker->get_unsat_assumptions_worker()) {
                    if (auto it = act_to_idx.find(ua); it != act_to_idx.end()) {
                        out_core.push_back(it->second);
                    }
                }
                std::sort(out_core.begin(), out_core.end());
                out_core.erase(std::unique(out_core.begin(), out_core.end()), out_core.end());
            }
            return LBool::UNSAT;
        }
        if (st == LBool::SAT && out_sat_worker) {
            *out_sat_worker = std::move(worker);
        }
        return st;
    }

    // Check if candidate quantified lemma `cand_q` (over `prob_.rels[rel_id].canonical_params`)
    // is satisfied by clause `c` from body frame `body_lvl` (with optional self-inductiveness).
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
        std::vector<Term*> sk_vars;
        std::unordered_map<TermVariable*, Term*> sk_sub;
        for (TermVariable* qv : hq->variables()) {
            TermVariable* sk = th_.create_fresh_term_variable("qsk", qv->sort());
            sk_sub[qv] = sk;
            sk_vars.push_back(sk);
        }
        Term* neg_head = simplify_chc_term(th_, th_.mk_not(substitute_term(th_, hq->subformula(), sk_sub)));
        if (neg_head == th_.false_term()) return LBool::UNSAT;

        std::vector<Term*> ground_body;
        std::vector<QuantifiedFormula*> active_quants;
        if (c.constraint && c.constraint != th_.true_term()) {
            ground_body.push_back(c.constraint);
        }
        ground_body.push_back(neg_head);

        for (const RelApp& b : c.body) {
            std::vector<Term*> bg;
            std::vector<QuantifiedFormula*> bq;
            collect_active_lemmas(b.rel_id, body_lvl, bg, bq);
            const auto& bp = prob_.rels[b.rel_id].canonical_params;
            for (Term* g : bg) {
                Term* sg = simplify_chc_term(th_, subst_rel_params(th_, bp, b.args, g));
                if (sg == th_.false_term()) return LBool::UNSAT;
                if (sg != th_.true_term()) ground_body.push_back(sg);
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

        // Collect ground instantiation indices: Skolem constants + select/store indices.
        std::vector<Term*> g_indices;
        TermSet seen_idx;
        for (Term* sk : sk_vars) {
            if (seen_idx.insert(sk).second) g_indices.push_back(sk);
        }
        for (Term* g : ground_body) collect_index_terms(g, g_indices, seen_idx);

        std::vector<Term*> insts;
        TermSet seen_inst;
        for (QuantifiedFormula* q : active_quants) {
            instantiate_quant_into(q, g_indices, insts, seen_inst);
        }

        ChcWorkerSolver worker(th_, worker_mode(), 0, timeout_, cfg_.sat_solver);
        for (Term* g : ground_body) worker.assert_formula(g);
        for (Term* inst : insts) worker.assert_formula(inst);

        std::vector<Term*> size_axioms;
        ChcVerifier::collect_dt_size_axioms(th_, ground_body, size_axioms);
        for (Term* ax : size_axioms) worker.assert_formula(ax);

        LBool st = worker.check_sat();
        if (st == LBool::SAT && !active_quants.empty()) {
            st = refine_quant_sat_model(worker, active_quants, g_indices, {}, seen_inst);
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

    // Check if `cube_lits` is blocked in frame `F[lvl](rel_id)` directly.
    bool is_cube_blocked_in_frame(uint32_t rel_id,
                                  uint32_t lvl,
                                  std::span<Term* const> cube_lits) const {
        if (lvl == 0) return false;
        std::vector<Term*> bg;
        std::vector<QuantifiedFormula*> bq;
        collect_active_lemmas(rel_id, lvl, bg, bq);
        if (bg.empty() && bq.empty()) return false;

        std::vector<Term*> g_indices;
        TermSet seen_idx;
        for (Term* g : bg) collect_index_terms(g, g_indices, seen_idx);
        for (Term* l : cube_lits) collect_index_terms(l, g_indices, seen_idx);

        std::vector<Term*> insts;
        TermSet seen_inst;
        for (QuantifiedFormula* q : bq) instantiate_quant_into(q, g_indices, insts, seen_inst);

        ChcWorkerSolver worker(th_, worker_mode(), 0, timeout_, cfg_.sat_solver);
        for (Term* g : bg) worker.assert_formula(g);
        for (Term* l : cube_lits) worker.assert_formula(l);
        for (Term* inst : insts) worker.assert_formula(inst);

        LBool st = worker.check_sat();
        if (st == LBool::SAT && !bq.empty()) {
            st = refine_quant_sat_model(worker, bq, g_indices, {}, seen_inst);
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
                               std::unique_ptr<ChcWorkerSolver>* out_sat_worker = nullptr) const {
        out_union_core.clear();
        out_sat_cid = UINT32_MAX;
        std::unordered_set<size_t> core_set;

        // Check facts first so base reachability / fact-blocking is discovered immediately.
        for (int pass = 0; pass < 2; ++pass) {
            for (uint32_t cid : head_clauses_[rel_id]) {
                const HornClause& c = prob_.clauses[cid];
                if ((pass == 0) != c.is_fact()) continue;
                if (body_lvl == 0 && !c.is_fact()) continue;
                std::vector<size_t> c_core;
                std::unique_ptr<ChcWorkerSolver> sw;
                LBool st = check_clause_ground(c, body_lvl, cube_lits, use_self_inductive, c_core,
                                               out_sat_worker ? &sw : nullptr);
                if (st == LBool::SAT) {
                    out_sat_cid = cid;
                    if (out_sat_worker) *out_sat_worker = std::move(sw);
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
    // using Multi-Theory MBP (`helix::mbp::generalize_model`).
    Term* project_predecessor_mbp(const HornClause& c,
                                  size_t target_bi,
                                  uint32_t body_lvl,
                                  Term* head_cube,
                                  ChcWorkerSolver& sat_worker) const {
        const RelApp& tb = c.body[target_bi];
        const auto& bparams = prob_.rels[tb.rel_id].canonical_params;
        if (bparams.empty()) return th_.true_term();

        std::vector<Term*> pforms;
        if (c.constraint && c.constraint != th_.true_term()) {
            pforms.push_back(c.constraint);
        }
        if (head_cube && head_cube != th_.true_term() && c.head.has_value()) {
            const auto& hp = prob_.rels[c.head->rel_id].canonical_params;
            pforms.push_back(subst_rel_params(th_, hp, c.head->args, head_cube));
        }

        // Constrain sibling body slots in nonlinear clauses using their active ground frame lemmas
        for (size_t j = 0; j < c.body.size(); ++j) {
            if (j == target_bi || body_lvl == 0) continue;
            std::vector<Term*> bg;
            std::vector<QuantifiedFormula*> bq;
            collect_active_lemmas(c.body[j].rel_id, body_lvl, bg, bq);
            const auto& jp = prob_.rels[c.body[j].rel_id].canonical_params;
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
        std::vector<Term*> elim_terms;
        elim_terms.reserve(c.vars.size());
        for (TermVariable* v : c.vars) {
            if (!keep_set.count(v)) elim_terms.push_back(v);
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
                    if (simp && simp != th_.false_term() && (simp != th_.true_term() || bparams.empty())) {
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

    // Seed cheap verified inductive ground bounds (p >= 0, p > 0, p1 <= p2) at INF_LEVEL.
    void seed_inductive_scalar_bounds() {
        Sort* is = th_.int_sort();
        Sort* i2[2] = {is, is};
        FunctionSymbol* geq_f = th_.get_function(smtlib::GEQ, i2);
        FunctionSymbol* gt_f = th_.get_function(smtlib::GT, i2);
        FunctionSymbol* leq_f = th_.get_function(smtlib::LEQ, i2);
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
                    for (TermVariable* bnd : meta.bounds) {
                        if (ctr != bnd) cands.push_back(th_.term(leq_f, ctr, bnd));
                    }
                }

                for (Term* cand : cands) {
                    if (is_cancelled()) return;
                    if (lemma_idx_[r].count(cand)) continue;
                    std::vector<Term*> neg_cube;
                    negate_lemma_to_cube(th_, cand, neg_cube);
                    std::vector<size_t> core;
                    uint32_t sat_cid = UINT32_MAX;
                    if (check_rel_transition(r, INF_LEVEL, neg_cube, true, core, sat_cid) == LBool::UNSAT) {
                        if (add_lemma(r, INF_LEVEL, cand, false)) any_added = true;
                    }
                }
            }
            if (!any_added) break;
        }
    }

    // Seed verified INF_LEVEL quantified invariants from self-loop `store` write patterns
    // (single-array writes, paired-array writes, and chained array copies/sums) and propagate
    // verified INF_LEVEL quantified lemmas forward across inter-relation transitions.
    void seed_loop_write_quant_invariants() {
        Sort* is = th_.int_sort();
        Sort* i2[2] = {is, is};
        FunctionSymbol* leq_f = th_.get_function(smtlib::LEQ, i2);
        FunctionSymbol* lt_f = th_.get_function(smtlib::LT, i2);
        FunctionSymbol* plus_f = th_.get_function(smtlib::PLUS, i2);
        FunctionSymbol* minus_f = th_.get_function(smtlib::MINUS, i2);
        TermVariable* qv = get_canonical_qvar(is);
        std::array<TermVariable*, 1> qarr{qv};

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
            if (lemma_idx_[r].count(qf)) return false;
            if (verify_quant_candidate(r, INF_LEVEL, qf)) {
                return add_lemma(r, INF_LEVEL, qf, true);
            }
            return false;
        };

        // Helper: given an index term `idx_c` in canonical params of `r` linear in counter `ctr`
        // (`idx_c = base + ctr` or `idx_c = ctr`), express `ctr` as `q - base` and return `base`
        // (or `0` if direct). Returns nullptr if `idx_c` doesn't have unit coeff on `ctr`.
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

        // Forward-propagate verified INF_LEVEL quantified lemmas across `prev_rel -> next_rel` clauses.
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
                    // Build inverse map: prev_canon_param -> next_canon_param
                    std::unordered_map<TermVariable*, Term*> prev_to_next;
                    for (const auto& [hp, bp_expr] : imap.head_to_body_arg) {
                        if (bp_expr && bp_expr->is_variable()) {
                            prev_to_next[bp_expr->as_var()] = hp;
                        }
                    }

                    // Snapshot prev_r's INF_LEVEL quantified lemmas
                    std::vector<QuantifiedFormula*> prev_qs;
                    for (const LemmaRec& lr : lemmas_[prev_r]) {
                        if (lr.is_quant && lr.max_level == INF_LEVEL &&
                            strip_annotations(lr.formula)->is_quantified()) {
                            prev_qs.push_back(strip_annotations(lr.formula)->as_quant());
                        }
                    }

                    for (QuantifiedFormula* pq : prev_qs) {
                        if (is_cancelled()) return any_added;
                        // Variant 1: replace loop exit counter by loop exit bound, then map prev -> next
                        std::vector<Term*> transformed;
                        for (const auto& [ctr, bnd] : imap.exit_bound_pairs) {
                            if (term_contains_var(pq, ctr) && prev_to_next.count(bnd)) {
                                std::unordered_map<TermVariable*, Term*> c2b{{ctr, bnd}};
                                transformed.push_back(substitute_term(th_, pq, c2b));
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
                            if (verify_quant_candidate(next_r, INF_LEVEL, mq)) {
                                if (add_lemma(next_r, INF_LEVEL, mq, true)) any_added = true;
                            }
                        }
                    }
                }
            }
            return any_added;
        };

        // Mine verified write invariants from self-loops, interleaved with forward propagation
        // (up to 12 passes so chained copy1..9 / copyInitSum1..3 / vector_diff cascade cleanly!).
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

                    std::unordered_map<TermVariable*, std::vector<Term*>> defs;
                    extract_guarded_eqs(c.constraint, defs);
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
                    std::vector<Term*> stk{c.constraint};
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
                            if (!val_pure) continue;

                            std::unordered_map<TermVariable*, Term*> csub{{ctr, ctr_as_q}};
                            Term* val_q = simplify_chc_term(th_, substitute_term(th_, sr.val_c, csub));
                            Term* sel_q = th_.term(th_.get_select_fun(sr.arr->sort()), sr.arr, qv);
                            Term* eq_q = th_.mk_eq(sel_q, val_q);
                            Term* guard_q = th_.mk_and(th_.term(leq_f, base_t, qv),
                                                       th_.term(lt_f, qv, th_.term(plus_f, base_t, ctr)));
                            if (try_seed_quant(r, guard_q, eq_q)) progress = true;

                            // Transitive composition: if `val_q` reads `(select src_arr idx_src)` and `r`
                            // ALREADY has an INF_LEVEL quantified equality for `src_arr` (e.g., `a1 = a2` or
                            // `a1 = 42`), try substituting that equality to learn `a1 = a3` or `b = 42 + incr`!
                            std::vector<ApplicationTerm*> val_sels;
                            collect_select_terms(val_q, val_sels);
                            if (val_sels.size() == 1) {
                                Term* src_arr = strip_annotations(val_sels[0]->param(0));
                                Term* src_idx = strip_annotations(val_sels[0]->param(1));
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
                                    auto try_compose = [&](Term* match_side, Term* repl_side) {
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
                                        // Canonicalize affine indices inside `repl_val` so cancelled intermediate
                                        // base pointers (e.g. `L3 + (-1)*L3`) drop out cleanly before forwarding!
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
                                        TermMap sm{{val_sels[0], repl_val}};
                                        Term* comp_val = simplify_chc_term(th_, substitute_terms_map(th_, val_q, sm));
                                        // Also canonicalize affine arithmetic on `comp_val` if Int-sorted (cancels +a - a!)
                                        if (comp_val->sort()->real_sort()->is_int_sort()) {
                                            comp_val = simplify_chc_term(
                                                th_, SMTAffineTerm::from_term(comp_val).to_term(th_, is));
                                        }
                                        Term* comp_eq = th_.mk_eq(sel_q, comp_val);
                                        if (try_seed_quant(r, guard_q, comp_eq)) progress = true;
                                    };
                                    try_compose(e0, e1);
                                    try_compose(e1, e0);
                                }
                            }
                        }

                        // 2. Paired-array simultaneous write of the same local value variable `v_raw`
                        for (size_t i = 0; i < stores.size(); ++i) {
                            for (size_t j = i + 1; j < stores.size(); ++j) {
                                if (stores[i].arr == stores[j].arr) continue;
                                if (stores[i].val_raw != stores[j].val_raw) continue;
                                Term* c1 = nullptr;
                                Term* b1 = extract_base_for_ctr(stores[i].idx_c, ctr, c1);
                                Term* c2 = nullptr;
                                Term* b2 = extract_base_for_ctr(stores[j].idx_c, ctr, c2);
                                if (!b1 || !b2) continue;
                                Term* idx2_q = simplify_chc_term(th_, th_.term(plus_f, b2, c1));
                                Term* sel1 = th_.term(th_.get_select_fun(stores[i].arr->sort()), stores[i].arr, qv);
                                Term* sel2 = th_.term(th_.get_select_fun(stores[j].arr->sort()), stores[j].arr, idx2_q);
                                Term* guard_q = th_.mk_and(th_.term(leq_f, b1, qv),
                                                           th_.term(lt_f, qv, th_.term(plus_f, b1, ctr)));
                                if (try_seed_quant(r, guard_q, th_.mk_eq(sel1, sel2))) progress = true;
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
    // incoming clause `in_cid` (from `prev_rel` -> `rel_id`) so multi-phase loops converge in 1 pass.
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

            // Find precomputed IncomingMap for `cid`
            const RelArrayMeta::IncomingMap* imap = nullptr;
            for (const auto& im : metas_[rel_id].incoming_maps) {
                if (im.clause_id == cid) { imap = &im; break; }
            }
            if (!imap) { all_helped = false; continue; }

            // Map `cand_q` into `prev_rel`'s canonical parameters.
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

            if (pure_mapped) {
                // Priority 1: replace loop exit bound `P` by `prev_rel`'s loop counter `E`!
                for (const auto& [ctr, bnd] : imap->exit_bound_pairs) {
                    if (term_contains_var(mapped, bnd)) {
                        std::unordered_map<TermVariable*, Term*> rsub{{bnd, ctr}};
                        push_pc(substitute_term(th_, mapped, rsub));
                    }
                }
                for (TermVariable* ctr : metas_[prev_rel].counters) {
                    for (TermVariable* bnd : metas_[prev_rel].bounds) {
                        if (term_contains_var(mapped, bnd)) {
                            std::unordered_map<TermVariable*, Term*> rsub{{bnd, ctr}};
                            push_pc(substitute_term(th_, mapped, rsub));
                        }
                    }
                }
                // Priority 2: mapped formula directly (for copy/pass-through phases)
                push_pc(mapped);
            }

            bool proved_prev = false;
            for (QuantifiedFormula* pc : prev_cands) {
                if (is_cancelled()) return false;
                if (lemma_idx_[prev_rel].count(pc)) {
                    proved_prev = true;
                    break;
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
            }
            if (!proved_prev) all_helped = false;
        }
        return all_helped;
    }

    // Minimize the guard of a verified quantified lemma `(forall ((q S)) (=> (and g1 .. gk) body))`
    // by dropping redundant guard conjuncts while preserving inductiveness at `target_lvl`.
    QuantifiedFormula* minimize_quant_guard(uint32_t rel_id,
                                            uint32_t target_lvl,
                                            QuantifiedFormula* q) const {
        if (!q || !q->is_forall() || q->variables().size() != 1) return q;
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
                            for (TermVariable* bnd : meta.bounds) {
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
            }

            // Reverse coupling (e.g., `array_reverse`): use pre-analyzed paired reverse sums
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
        }

        // --- Verify candidates soundly (bounded budget) ---
        const size_t max_probes = 28;
        size_t probed = 0;
        bool learned_any = false;

        for (QuantifiedFormula* cq : cand_qs) {
            if (probed++ >= max_probes || is_cancelled()) break;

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
                     uint32_t via_clause) {
        uint32_t id = static_cast<uint32_t>(pobs_.size());
        pobs_.push_back(PobNode{id, rel_id, level, depth, cube, parent_pob, via_clause, false});
        return id;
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
            std::unique_ptr<ChcWorkerSolver> sat_worker;
            LBool tr = check_rel_transition(rel_id, body_lvl, cube_lits, /*use_self_inductive=*/(body_lvl > 0),
                                            core, sat_cid, &sat_worker);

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
                // Reached a base fact clause! Reconstruct & verify CEX!
                ChcCounterexample cex;
                if (build_and_verify_linear_cex(pid, sat_cid, cex)) {
                    res.status = LBool::UNSAT;
                    res.cex = std::move(cex);
                    return LBool::UNSAT;
                }
                // If CEX verification failed (e.g., nonlinear branch), treat as unknown safely.
                return LBool::UNKNOWN;
            }

            if (lvl <= 1) {
                // Non-fact clause shouldn't fire at body_lvl == 0
                return LBool::UNKNOWN;
            }

            // Project predecessor cube onto body slot 0 using Multi-Theory MBP!
            size_t target_bi = 0;
            Term* pred_cube = project_predecessor_mbp(sc, target_bi, body_lvl, cube, *sat_worker);
            if (!pred_cube || pred_cube == th_.false_term()) return LBool::UNKNOWN;

            // Avoid cycling on identical `(rel, level, cube)`
            uint32_t child_rel = sc.body[target_bi].rel_id;
            uint32_t child_lvl = lvl - 1;
            bool dup = false;
            for (const PobNode& existing : pobs_) {
                if (!existing.closed && existing.rel_id == child_rel &&
                    existing.level == child_lvl && existing.cube == pred_cube) {
                    dup = true;
                    break;
                }
            }
            if (dup) return LBool::UNKNOWN;

            uint32_t child_id = add_pob(child_rel, child_lvl, pobs_[pid].depth + 1,
                                        pred_cube, pid, sat_cid);
            // Re-enqueue parent POB (to re-check once child is blocked) AND child POB (higher priority).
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
    std::vector<uint32_t> query_clauses_;
    std::vector<RelArrayMeta> metas_;

    std::vector<std::vector<LemmaRec>> lemmas_;
    std::vector<std::unordered_map<Term*, size_t, TermPtrHash, TermPtrEq>> lemma_idx_;
    std::vector<std::vector<ArraySample>> samples_;
    std::vector<std::unordered_map<Term*, uint32_t, TermPtrHash, TermPtrEq>> spec_tried_epoch_;
    std::vector<std::vector<uint32_t>> reach_by_rel_;
    std::unordered_map<Sort*, TermVariable*> canon_qvars_;
    std::vector<PobNode> pobs_;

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
