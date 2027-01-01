#include "chc/chc_verifier.hpp"

#include "chc/engines/ice/chc_ice_pcp.hpp"
#include "chc/engines/ice/chc_ice_str_teacher.hpp"
#include "chc/engines/ice/chc_ice_weq_diseq.hpp"
#include "convert/smt_affine_term.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"

#include <functional>
#include <unordered_set>

namespace helix::chc {

void ChcVerifier::collect_dt_size_axioms(Theory& th,
                                         std::span<Term* const> formulas,
                                         std::vector<Term*>& out_axioms) {
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_nodes;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_sized;
    std::vector<Term*> stk(formulas.begin(), formulas.end());
    std::vector<Term*> sized_args;

    while (!stk.empty()) {
        Term* t = stk.back();
        stk.pop_back();
        if (!t || !seen_nodes.insert(t).second) continue;
        if (t->is_application()) {
            auto* app = t->as_app();
            if (app->function()->name() == "_size" && app->num_params() == 1 &&
                app->param(0)->sort()->real_sort()->is_datatype_sort()) {
                if (seen_sized.insert(app->param(0)).second) {
                    sized_args.push_back(app->param(0));
                }
            }
            for (Term* p : app->parameters()) stk.push_back(p);
        } else if (t->is_let()) {
            for (Term* v : t->as_let()->values()) stk.push_back(v);
            stk.push_back(t->as_let()->subterm());
        } else if (t->is_quantified()) {
            stk.push_back(t->as_quant()->subformula());
        } else if (t->is_annotated()) {
            stk.push_back(t->as_annot()->subterm());
        }
    }

    if (sized_args.empty()) return;
    Sort* is = th.int_sort();
    Sort* i2[2] = {is, is};
    FunctionSymbol* geq_f = th.get_function(smtlib::GEQ, i2);
    FunctionSymbol* plus_f = th.get_function(smtlib::PLUS, i2);
    Term* one = th.numeral(1, is);

    // Emit axioms for each explicitly sized term:
    // - If x is a constructor application (C a_1 ... a_k), directly assert
    //   _size(x) = 1 + sum(_size(a_i)) and recursively process the strictly smaller arguments a_i.
    // - Otherwise, emit depth-1 case-split axioms (_size(x) >= 1 and is-C(x) => _size(x) = 1 + sum(_size(sel(x))))
    //   plus positivity _size(sel(x)) >= 1 WITHOUT unrolling fresh selectors infinitely.
    std::vector<Term*> queue = sized_args;
    size_t head = 0;
    const size_t max_terms = 64;
    while (head < queue.size() && queue.size() < max_terms) {
        Term* x = queue[head++];
        Sort* ds = x->sort()->real_sort();
        if (!ds->is_datatype_sort()) continue;
        SortSymbol* dsym = ds->symbol();
        Term* x_arr[1] = {x};
        Term* sx = th.term("_size", x_arr);
        out_axioms.push_back(th.term(geq_f, sx, one));

        if (x->is_application() && x->as_app()->function()->is_constructor()) {
            Term* sum = one;
            for (Term* arg : x->as_app()->parameters()) {
                if (arg->sort()->real_sort()->is_datatype_sort()) {
                    Term* aa[1] = {arg};
                    Term* sa = th.term("_size", aa);
                    sum = th.term(plus_f, sum, sa);
                    out_axioms.push_back(th.term(geq_f, sa, one));
                    if (seen_sized.insert(arg).second && queue.size() < max_terms) {
                        queue.push_back(arg);
                    }
                }
            }
            out_axioms.push_back(th.mk_eq(sx, sum));
            continue;
        }

        const auto& ctors = dsym->dt_constructors();
        for (size_t ci = 0; ci < ctors.size(); ++ci) {
            const auto& c = ctors[ci];
            FunctionSymbol* tester = th.instantiate_dt_tester(dsym, c.name, ds);
            Term* is_c = th.term(tester, x);
            Term* sum = one;
            for (size_t si = 0; si < c.selectors.size(); ++si) {
                FunctionSymbol* sel = th.instantiate_dt_selector(dsym, ci, si, ds->args());
                Sort* ss = sel->return_sort()->real_sort();
                if (ss->is_datatype_sort()) {
                    Term* field = th.term(sel, x);
                    Term* fa[1] = {field};
                    Term* sf = th.term("_size", fa);
                    sum = th.term(plus_f, sum, sf);
                    out_axioms.push_back(th.term(geq_f, sf, one));
                }
            }
            out_axioms.push_back(th.mk_implies(is_c, th.mk_eq(sx, sum)));
        }
    }
}

namespace {

Term* unwrap_store_base_v(Term* arr) {
    Term* cur = strip_annotations(arr);
    while (cur && cur->is_application() && cur->as_app()->function()->name() == smtlib::STORE &&
           cur->as_app()->num_params() == 3) {
        cur = strip_annotations(cur->as_app()->param(0));
    }
    return cur;
}

struct VerifierIndexPool {
    std::vector<Term*> all;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_all;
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

    void propagate_aliases() {
        if (arr_aliases.empty()) return;
        bool changed = true;
        for (int pass = 0; pass < 8 && changed; ++pass) {
            changed = false;
            for (const auto& [a, b] : arr_aliases) {
                auto sync_dir = [&](Term* src, Term* dst) {
                    auto it = by_arr.find(src);
                    if (it == by_arr.end() || it->second.empty()) return;
                    auto copy = it->second;
                    auto& dst_vec = by_arr[dst];
                    for (Term* idx : copy) {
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

void collect_verifier_index_pool(Term* root, VerifierIndexPool& pool) {
    if (!root) return;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> vis;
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
                Term* base_arr = unwrap_store_base_v(app->param(0));
                Term* idx = strip_annotations(app->param(1));
                pool.add_for_arr(base_arr, idx);
            } else if (nm == smtlib::EQUALS && app->num_params() == 2 &&
                       app->param(0)->sort()->real_sort()->is_array_sort()) {
                Term* a0 = strip_annotations(app->param(0));
                Term* a1 = strip_annotations(app->param(1));
                Term* b0 = unwrap_store_base_v(a0);
                Term* b1 = unwrap_store_base_v(a1);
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

void collect_quant_select_patterns(Term* body,
                                   TermVariable* qv,
                                   std::vector<std::pair<Term*, Term*>>& out_pats) {
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> vis;
    std::vector<Term*> stk{body};
    while (!stk.empty()) {
        Term* t = strip_annotations(stk.back());
        stk.pop_back();
        if (!t || !vis.insert(t).second) continue;
        if (t->is_quantified()) continue;
        if (t->is_application()) {
            auto* app = t->as_app();
            if (app->function()->name() == smtlib::SELECT && app->num_params() == 2) {
                Term* arr = unwrap_store_base_v(app->param(0));
                Term* idx = strip_annotations(app->param(1));
                if (idx && term_contains_var(idx, qv)) {
                    bool dup = false;
                    for (const auto& [ea, ei] : out_pats) {
                        if (ea == arr && ei == idx) { dup = true; break; }
                    }
                    if (!dup) out_pats.emplace_back(arr, idx);
                }
            }
            for (Term* p : app->parameters()) stk.push_back(p);
        } else if (t->is_let()) {
            for (Term* v : t->as_let()->values()) stk.push_back(v);
            stk.push_back(t->as_let()->subterm());
        }
    }
}

void collect_store_keys_from_model_val(Term* val, std::vector<Term*>& out_keys) {
    Term* cur = strip_annotations(val);
    while (cur && cur->is_application() && cur->as_app()->function()->name() == smtlib::STORE &&
           cur->as_app()->num_params() == 3) {
        out_keys.push_back(strip_annotations(cur->as_app()->param(1)));
        cur = strip_annotations(cur->as_app()->param(0));
    }
}

// Verify a single clause with sound Skolemization of negated top-level universal head conjuncts
// and sound ground instantiation of positive top-level universal body conjuncts.
bool verify_quantified_clause(Theory& th,
                              const std::vector<Term*>& body_conjs,
                              Term* head_term,
                              bool pure_bv,
                              uint32_t clause_id,
                              std::string& out_error,
                              const TimeoutHandler* timeout,
                              const std::string& sat_solver) {
    std::vector<Term*> ground_body;
    std::vector<QuantifiedFormula*> univ_body;
    for (Term* bc : body_conjs) {
        std::vector<Term*> flat;
        flatten_conjunction(bc, flat);
        for (Term* f : flat) {
            f = simplify_chc_term(th, f);
            if (!f || f == th.true_term()) continue;
            if (f == th.false_term()) return true;
            Term* sf = strip_annotations(f);
            if (sf->is_quantified() && sf->as_quant()->is_forall()) {
                univ_body.push_back(sf->as_quant());
            } else {
                ground_body.push_back(f);
            }
        }
    }

    std::vector<Term*> head_conjs;
    if (!head_term || head_term == th.false_term()) {
        head_conjs.push_back(th.false_term());
    } else if (head_term == th.true_term()) {
        return true;
    } else {
        flatten_conjunction(head_term, head_conjs);
    }

    for (Term* raw_hi : head_conjs) {
        if (timeout && timeout->is_termination_requested()) {
            out_error = "Verification timed out / cancelled";
            return false;
        }
        Term* hi = simplify_chc_term(th, raw_hi);
        if (!hi || hi == th.true_term()) continue;

        // Sound Skolemization of negated universal head conjunct:
        // not (forall q. psi(q))  <=>_sat  not psi(sk_q)
        std::vector<Term*> skolem_vars;
        Term* neg_hi = nullptr;
        Term* shi = strip_annotations(hi);
        if (shi == th.false_term()) {
            neg_hi = th.true_term();
        } else if (shi->is_quantified() && shi->as_quant()->is_forall()) {
            auto* q = shi->as_quant();
            std::unordered_map<TermVariable*, Term*> sk_sub;
            sk_sub.reserve(q->variables().size() * 2 + 1);
            for (TermVariable* qv : q->variables()) {
                TermVariable* sk = th.create_fresh_term_variable("vsk", qv->sort());
                sk_sub[qv] = sk;
                skolem_vars.push_back(sk);
            }
            neg_hi = simplify_chc_term(th, th.mk_not(substitute_term(th, q->subformula(), sk_sub)));
        } else {
            neg_hi = simplify_chc_term(th, th.mk_not(hi));
        }

        if (neg_hi == th.false_term()) continue;

        // Gather ground instantiation terms grouped by array + equality aliases.
        VerifierIndexPool idx_pool;
        for (Term* sk : skolem_vars) idx_pool.add_global(sk);
        for (Term* gb : ground_body) collect_verifier_index_pool(gb, idx_pool);
        collect_verifier_index_pool(neg_hi, idx_pool);
        idx_pool.propagate_aliases();
        const std::vector<Term*>& ground_indices = idx_pool.all;

        // Build sound ground instantiations of positive universal body conjuncts.
        std::vector<Term*> inst_formulas;
        std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_inst;

        auto add_inst_1 = [&](QuantifiedFormula* q, Term* cand) {
            if (!cand || q->variables().size() != 1) return;
            TermVariable* qv = q->variables()[0];
            if (!cand->sort()->real_sort()->equals_sort(qv->sort()->real_sort())) return;
            std::unordered_map<TermVariable*, Term*> sub{{qv, cand}};
            Term* inst = simplify_chc_term(th, substitute_term(th, q->subformula(), sub));
            if (inst && inst != th.true_term() && seen_inst.insert(inst).second) {
                inst_formulas.push_back(inst);
            }
        };

        auto add_inst_2 = [&](QuantifiedFormula* q, Term* c0, Term* c1) {
            if (!c0 || !c1 || q->variables().size() != 2) return;
            TermVariable* q0 = q->variables()[0];
            TermVariable* q1 = q->variables()[1];
            if (!c0->sort()->real_sort()->equals_sort(q0->sort()->real_sort())) return;
            if (!c1->sort()->real_sort()->equals_sort(q1->sort()->real_sort())) return;
            std::unordered_map<TermVariable*, Term*> sub{{q0, c0}, {q1, c1}};
            Term* inst = simplify_chc_term(th, substitute_term(th, q->subformula(), sub));
            if (inst && inst != th.true_term() && seen_inst.insert(inst).second) {
                inst_formulas.push_back(inst);
            }
        };

        auto collect_affine_cands = [&](QuantifiedFormula* q,
                                        TermVariable* qv,
                                        TermVariable* other_qv,
                                        const std::vector<Term*>& src_indices,
                                        size_t max_cands,
                                        std::vector<Term*>& out_cands,
                                        const VerifierIndexPool* pool = nullptr) {
            Sort* qs = qv->sort()->real_sort();
            std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_c;
            auto push_cand = [&](Term* t) {
                if (!t || !t->sort()->real_sort()->equals_sort(qs)) return;
                if (out_cands.size() >= max_cands) return;
                if (seen_c.insert(t).second) out_cands.push_back(t);
            };
            std::vector<std::pair<Term*, Term*>> pats;
            collect_quant_select_patterns(q->subformula(), qv, pats);
            if (!pool) {
                for (Term* gi : src_indices) push_cand(gi);
            } else if (pats.empty()) {
                for (Term* gi : pool->all) push_cand(gi);
                return;
            }

            for (const auto& [pat_arr, pat] : pats) {
                if (other_qv && term_contains_var(pat, other_qv)) continue;
                const std::vector<Term*>* src = &src_indices;
                if (pool) {
                    if (!pat_arr->is_variable()) {
                        src = &pool->all;
                    } else {
                        auto it = pool->by_arr.find(pat_arr);
                        if (it == pool->by_arr.end() || it->second.empty()) continue;
                        src = &it->second;
                    }
                }
                if (!qs->is_int_sort()) {
                    if (pat == qv) {
                        for (Term* gi : *src) push_cand(gi);
                    }
                    continue;
                }
                SMTAffineTerm paff = SMTAffineTerm::from_term(pat);
                Rational cq = Rational::zero();
                for (const auto& se : paff.summands()) {
                    if (se.key == qv) { cq = se.value; break; }
                }
                if (cq.is_zero() || !cq.is_integral()) continue;
                bool nested_qv = false;
                for (const auto& se : paff.summands()) {
                    if (se.key != qv && term_contains_var(se.key, qv)) {
                        nested_qv = true;
                        break;
                    }
                }
                if (nested_qv) continue;
                SMTAffineTerm rest = paff;
                rest.add(cq.negate(), qv);
                BigInt ci = cq.numerator();

                for (Term* gi : *src) {
                    if (!gi->sort()->real_sort()->is_int_sort()) continue;
                    SMTAffineTerm diff = SMTAffineTerm::from_term(gi);
                    diff.add(Rational::mone(), rest);
                    if (ci == BigInt(1)) {
                        push_cand(simplify_chc_term(th, diff.to_term(th, th.int_sort())));
                    } else if (ci == BigInt(-1)) {
                        diff.negate();
                        push_cand(simplify_chc_term(th, diff.to_term(th, th.int_sort())));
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
                            push_cand(simplify_chc_term(th, diff.to_term(th, th.int_sort())));
                        }
                    }
                }
            }
        };

        auto instantiate_round = [&]() {
            for (QuantifiedFormula* q : univ_body) {
                if (q->variables().size() == 1) {
                    std::vector<Term*> cands;
                    collect_affine_cands(q, q->variables()[0], nullptr, ground_indices, 32, cands, &idx_pool);
                    for (Term* c : cands) add_inst_1(q, c);
                } else if (q->variables().size() == 2) {
                    TermVariable* q0 = q->variables()[0];
                    TermVariable* q1 = q->variables()[1];
                    std::vector<Term*> c0, c1;
                    collect_affine_cands(q, q0, q1, ground_indices, 16, c0, &idx_pool);
                    collect_affine_cands(q, q1, q0, ground_indices, 16, c1, &idx_pool);
                    size_t emitted = 0;
                    for (Term* a : c0) {
                        for (Term* b : c1) {
                            if (emitted >= 96) break;
                            size_t prev_sz = inst_formulas.size();
                            add_inst_2(q, a, b);
                            if (inst_formulas.size() > prev_sz) ++emitted;
                        }
                        if (emitted >= 96) break;
                    }
                }
            }
        };
        instantiate_round();
        // 1-hop E-matching saturation for transitive array relations
        if (!inst_formulas.empty() && inst_formulas.size() <= 32) {
            size_t prev_sz = inst_formulas.size();
            for (size_t k = 0; k < prev_sz; ++k) collect_verifier_index_pool(inst_formulas[k], idx_pool);
            idx_pool.propagate_aliases();
            instantiate_round();
        }

        // First check: ground body + Skolemized negated head + sound ground instantiations.
        // Because every instantiation is logically entailed by `univ_body`, UNSAT here is 100% sound.
        std::vector<Term*> base_check = ground_body;
        if (neg_hi != th.true_term()) base_check.push_back(neg_hi);
        for (Term* inst : inst_formulas) base_check.push_back(inst);

        std::vector<Term*> size_axioms;
        ChcVerifier::collect_dt_size_axioms(th, base_check, size_axioms);

        ChcWorkerSolver worker(th, pure_bv ? WorkerMode::NativeBv : WorkerMode::Standard,
                               0, timeout, sat_solver);
        for (Term* f : base_check) worker.assert_formula(f);
        for (Term* ax : size_axioms) worker.assert_formula(ax);
        LBool r = worker.check_sat();
        if (r == LBool::UNSAT) continue;

        // Sound model-guided instantiation refinement (up to 3 rounds) if SAT due to a missing key.
        if (r == LBool::SAT && !univ_body.empty()) {
            // Collect array terms occurring inside univ_body so we can read their concrete store keys.
            std::vector<Term*> q_arrays;
            std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_qa;
            for (QuantifiedFormula* q : univ_body) {
                std::unordered_set<Term*, TermPtrHash, TermPtrEq> vis;
                std::vector<Term*> stk{q->subformula()};
                while (!stk.empty()) {
                    Term* t = strip_annotations(stk.back());
                    stk.pop_back();
                    if (!t || !vis.insert(t).second) continue;
                    if (t->sort()->real_sort()->is_array_sort() && t->is_variable()) {
                        if (seen_qa.insert(t).second) q_arrays.push_back(t);
                    }
                    if (t->is_application()) {
                        for (Term* p : t->as_app()->parameters()) stk.push_back(p);
                    }
                }
            }
            std::vector<Term*> all_known = ground_indices;
            std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_known(all_known.begin(), all_known.end());
            auto is_viol = [&](Term* inst) -> bool {
                if (!inst || inst == th.true_term()) return false;
                Term* s = strip_annotations(inst);
                if (s->is_application() && s->as_app()->function()->name() == smtlib::IMPLIES &&
                    s->as_app()->num_params() == 2) {
                    if (worker.eval(s->as_app()->param(0)) == th.false_term()) return false;
                    return worker.eval(s->as_app()->param(1)) != th.true_term();
                }
                return worker.eval(inst) != th.true_term();
            };
            for (int round = 0; round < 3 && r == LBool::SAT; ++round) {
                std::vector<Term*> new_cands;
                std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_nc;
                auto push_nc = [&](Term* t) {
                    if (!t || !t->free_vars().empty() || term_has_leaked_aux_symbol(t)) return;
                    if (seen_nc.insert(t).second) new_cands.push_back(t);
                    if (seen_known.insert(t).second) all_known.push_back(t);
                };
                for (Term* sk : skolem_vars) {
                    if (Term* ev = worker.eval(sk)) push_nc(ev);
                }
                for (Term* arr : q_arrays) {
                    if (Term* av = worker.eval(arr)) {
                        std::vector<Term*> keys;
                        collect_store_keys_from_model_val(av, keys);
                        for (Term* k : keys) push_nc(k);
                    }
                }
                size_t before = inst_formulas.size();
                constexpr size_t kMaxViol = 24;
                for (QuantifiedFormula* q : univ_body) {
                    if (inst_formulas.size() - before >= kMaxViol) break;
                    if (q->variables().size() == 1) {
                        TermVariable* qv = q->variables()[0];
                        std::vector<Term*> cands;
                        collect_affine_cands(q, qv, nullptr, new_cands, 24, cands);
                        for (Term* c : cands) {
                            if (inst_formulas.size() - before >= kMaxViol) break;
                            std::unordered_map<TermVariable*, Term*> sub{{qv, c}};
                            Term* inst = simplify_chc_term(th, substitute_term(th, q->subformula(), sub));
                            if (inst && inst != th.true_term() && !seen_inst.count(inst) && is_viol(inst)) {
                                seen_inst.insert(inst);
                                inst_formulas.push_back(inst);
                            }
                        }
                    } else if (q->variables().size() == 2) {
                        TermVariable* q0 = q->variables()[0];
                        TermVariable* q1 = q->variables()[1];
                        std::vector<Term*> nc0, nc1, ac0, ac1;
                        collect_affine_cands(q, q0, q1, new_cands, 12, nc0);
                        collect_affine_cands(q, q1, q0, new_cands, 12, nc1);
                        collect_affine_cands(q, q0, q1, all_known, 16, ac0);
                        collect_affine_cands(q, q1, q0, all_known, 16, ac1);
                        auto try_pair = [&](Term* a, Term* b) {
                            if (inst_formulas.size() - before >= kMaxViol) return;
                            std::unordered_map<TermVariable*, Term*> sub{{q0, a}, {q1, b}};
                            Term* inst = simplify_chc_term(th, substitute_term(th, q->subformula(), sub));
                            if (inst && inst != th.true_term() && !seen_inst.count(inst) && is_viol(inst)) {
                                seen_inst.insert(inst);
                                inst_formulas.push_back(inst);
                            }
                        };
                        for (Term* a : nc0) for (Term* b : ac1) try_pair(a, b);
                        for (Term* a : ac0) for (Term* b : nc1) try_pair(a, b);
                    }
                }
                if (inst_formulas.size() == before) break;
                for (size_t k = before; k < inst_formulas.size(); ++k) {
                    worker.assert_formula(inst_formulas[k]);
                }
                r = worker.check_sat();
            }
            if (r == LBool::UNSAT) continue;
        }

        // Fallback: assert full quantified premises (univ_body) alongside ground instances.
        if (!univ_body.empty()) {
            for (QuantifiedFormula* q : univ_body) worker.assert_formula(q);
            r = worker.check_sat();
            if (r == LBool::UNSAT) continue;
        }

        out_error = "Invariant verification failed on clause #" + std::to_string(clause_id) +
                    " (expected unsat, got " + std::string(lbool_to_string(r)) + ")";
        return false;
    }
    return true;
}

} // namespace

bool ChcVerifier::verify_solution(const ChcProblem& prob,
                                  const ChcSolution& sol,
                                  std::string& out_error,
                                  const TimeoutHandler* timeout,
                                  const std::string& sat_solver) {
    Theory& th = *prob.th;
    for (const RelSym& r : prob.rels) {
        if (const RelInvariant* inv = sol.find(r.id)) {
            if (inv->body) {
                if (term_has_leaked_aux_symbol(inv->body)) {
                    out_error = "Invariant for relation " + r.name + " contains leaked internal auxiliary symbol";
                    return false;
                }
                std::unordered_set<TermVariable*> allowed(inv->params.begin(), inv->params.end());
                for (TermVariable* fv : inv->body->free_vars()) {
                    if (!allowed.count(fv)) {
                        out_error = "Invariant for relation " + r.name + " contains unbound variable " +
                                    std::string(fv->name());
                        return false;
                    }
                }
            }
        }
    }
    const bool has_strings = prob.has_strings();
    const bool pure_bv = !has_strings && prob.has_bv() && !prob.has_ints() &&
                         !prob.has_reals() && !prob.has_datatypes();
    const WorkerMode wmode = has_strings ? WorkerMode::Strings
                                         : (pure_bv ? WorkerMode::NativeBv : WorkerMode::Standard);

    std::unique_ptr<ChcStrExactTeacher> exact_str_teacher;
    std::vector<strings::ReId> exact_rel_res;
    if (has_strings) {
        exact_str_teacher = std::make_unique<ChcStrExactTeacher>(prob, 4096u);
        if (exact_str_teacher->has_any_exact()) {
            exact_rel_res.assign(prob.rels.size(), strings::kInvalidRe);
            for (const RelSym& r : prob.rels) {
                if (const RelInvariant* inv = sol.find(r.id)) {
                    exact_rel_res[r.id] = exact_str_teacher->compile_rel_invariant(r.id, inv->body);
                } else {
                    exact_rel_res[r.id] = strings::kReNone;
                }
            }
        } else {
            exact_str_teacher.reset();
        }
    }

    for (const HornClause& c : prob.clauses) {
        if (timeout && timeout->is_termination_requested()) {
            out_error = "Verification timed out / cancelled";
            return false;
        }

        if (has_strings) {
            if (ChcPcpSolver::try_verify_pcp_clause(th, prob, sol, c.id) ||
                ChcPcpSolver::try_verify_lyndon_clause(th, prob, sol, c.id)) {
                continue;
            }
        }

        if (exact_str_teacher && exact_str_teacher->is_exact(c.id)) {
            auto er = exact_str_teacher->check_clause(c.id, exact_rel_res, 4096u);
            if (er.status == ChcStrExactTeacher::CheckResult::Status::Included) {
                continue;
            }
            if (er.status == ChcStrExactTeacher::CheckResult::Status::Counterexample) {
                out_error = "Invariant verification failed on clause #" + std::to_string(c.id) +
                            " (exact automata counterexample)";
                return false;
            }
            // Unknown or Fallback falls through to strict StringTheory check below.
        }

        std::vector<Term*> body_conjs;
        body_conjs.reserve(c.body.size() + 1);
        bool body_unsat = false;
        bool has_quant = false;
        for (const RelApp& b : c.body) {
            Term* bi = sol.substitute_app(th, prob, b);
            if (bi == th.false_term()) {
                body_unsat = true;
                break;
            }
            if (bi != th.true_term()) {
                if (term_contains_quantifier(bi)) has_quant = true;
                body_conjs.push_back(bi);
            }
        }
        if (body_unsat) continue;

        if (c.constraint && c.constraint != th.true_term()) {
            if (term_contains_quantifier(c.constraint)) has_quant = true;
            body_conjs.push_back(c.constraint);
        }

        Term* hi = c.head.has_value() ? sol.substitute_app(th, prob, *c.head) : th.false_term();
        if (hi == th.true_term()) continue;
        if (hi && term_contains_quantifier(hi)) has_quant = true;

        if (has_quant) {
            if (!verify_quantified_clause(th, body_conjs, hi, pure_bv, c.id, out_error, timeout, sat_solver)) {
                return false;
            }
            continue;
        }

        std::vector<Term*> conj = std::move(body_conjs);
        if (hi && hi != th.false_term()) {
            conj.push_back(th.mk_not(hi));
        }

        Term* neg_clause = simplify_chc_term(th, mk_conj(th, conj));
        if (neg_clause == th.false_term()) continue;
        if (has_strings && WeqDiseqProver::try_refute_clause_conjuncts(th, neg_clause)) continue;

        std::vector<Term*> size_axioms;
        Term* one_f[1] = {neg_clause};
        collect_dt_size_axioms(th, one_f, size_axioms);

        ChcWorkerSolver worker(th, wmode, 0, timeout, sat_solver);
        worker.assert_formula(neg_clause);
        for (Term* ax : size_axioms) {
            worker.assert_formula(ax);
        }
        LBool r = worker.check_sat();
        if (r != LBool::UNSAT) {
            if (has_strings && r == LBool::UNKNOWN) {
                out_error = "clause-unknown-strings: #" + std::to_string(c.id);
            } else {
                out_error = "Invariant verification failed on clause #" + std::to_string(c.id) +
                            " (expected unsat, got " + std::string(lbool_to_string(r)) + ")";
            }
            return false;
        }
    }
    return true;
}

bool ChcVerifier::verify_counterexample(const ChcProblem& prob,
                                        const ChcCounterexample& cex,
                                        std::string& out_error,
                                        const TimeoutHandler* timeout,
                                        const std::string& sat_solver,
                                        ChcCounterexample* populate_instances) {
    if (!cex.valid || cex.nodes.empty() || cex.root >= cex.nodes.size()) {
        out_error = "Invalid counterexample: empty or out-of-range root";
        return false;
    }

    // 1. Structural & acyclicity check
    std::vector<uint8_t> color(cex.nodes.size(), 0); // 0=unvisited, 1=visiting, 2=done
    std::function<bool(uint32_t)> check_dag = [&](uint32_t nid) -> bool {
        if (nid >= cex.nodes.size()) {
            out_error = "Counterexample child node ID out of range";
            return false;
        }
        if (color[nid] == 1) {
            out_error = "Counterexample derivation contains a cycle";
            return false;
        }
        if (color[nid] == 2) return true;
        color[nid] = 1;
        const CexNode& n = cex.nodes[nid];
        if (n.clause_id >= prob.clauses.size()) {
            out_error = "Counterexample node references invalid clause ID " + std::to_string(n.clause_id);
            return false;
        }
        const HornClause& c = prob.clauses[n.clause_id];
        if (n.children.size() != c.body.size()) {
            out_error = "Counterexample node children count mismatch with clause body";
            return false;
        }
        for (size_t k = 0; k < c.body.size(); ++k) {
            uint32_t cid = n.children[k];
            if (cid >= cex.nodes.size()) {
                out_error = "Counterexample child ID out of range";
                return false;
            }
            const HornClause& cc = prob.clauses[cex.nodes[cid].clause_id];
            if (!cc.head.has_value() || cc.head->rel_id != c.body[k].rel_id) {
                out_error = "Counterexample child head relation does not match parent body relation";
                return false;
            }
            if (!check_dag(cid)) return false;
        }
        color[nid] = 2;
        return true;
    };

    if (!check_dag(cex.root)) return false;
    if (!prob.clauses[cex.nodes[cex.root].clause_id].is_query()) {
        out_error = "Counterexample root is not a query clause";
        return false;
    }

    // 2. Semantic validation: first check the acyclic DAG with per-node memoization (O(|V|)
    // variables & constraints — sound because any satisfying assignment of an acyclic DAG
    // induces a valid ground derivation tree by assigning identical values to every copy of a
    // shared node). If the DAG has shared nodes and the shared-valuation formula is UNSAT
    // (e.g., an engine structurally shared a clause node with distinct argument tuples),
    // fall back to bounded tree unfolding.
    Theory& th = *prob.th;
    const bool has_strings = prob.has_strings();
    const bool pure_bv = !has_strings && prob.has_bv() && !prob.has_ints() &&
                         !prob.has_reals() && !prob.has_datatypes();
    const WorkerMode wmode = has_strings ? WorkerMode::Strings
                                         : (pure_bv ? WorkerMode::NativeBv : WorkerMode::Standard);

    auto run_semantic_check = [&](bool memoize_dag, bool& out_had_shared) -> bool {
        out_had_shared = false;
        std::vector<Term*> constraints;
        size_t visit_count = 0;
        const size_t kMaxNodes = memoize_dag ? 65536u : 4096u;
        std::unordered_map<uint32_t, std::vector<Term*>> memo_head;
        std::unordered_map<uint32_t, std::pair<uint32_t, std::vector<Term*>>> node_head_terms;
        std::unordered_map<uint32_t, std::unordered_map<TermVariable*, Term*>> node_var_renames;

        std::function<bool(uint32_t, std::vector<Term*>&)> unfold =
            [&](uint32_t nid, std::vector<Term*>& out_head_args) -> bool {
            if (memoize_dag) {
                auto mit = memo_head.find(nid);
                if (mit != memo_head.end()) {
                    out_had_shared = true;
                    out_head_args = mit->second;
                    return true;
                }
            }
            if (++visit_count > kMaxNodes) {
                out_error = "Counterexample unfolding exceeded node limit";
                return false;
            }
            const CexNode& n = cex.nodes[nid];
            const HornClause& c = prob.clauses[n.clause_id];
            std::unordered_map<TermVariable*, Term*> rename;
            for (TermVariable* v : c.vars) {
                rename[v] = th.create_fresh_term_variable("cx", v->sort());
            }
            if (populate_instances && !node_var_renames.count(nid)) {
                node_var_renames.emplace(nid, rename);
            }
            if (c.constraint && c.constraint != th.true_term()) {
                constraints.push_back(substitute_term(th, c.constraint, rename));
            }
            for (size_t k = 0; k < c.body.size(); ++k) {
                std::vector<Term*> child_head;
                if (!unfold(n.children[k], child_head)) return false;
                if (child_head.size() != c.body[k].args.size()) {
                    out_error = "Counterexample arity mismatch on edge";
                    return false;
                }
                for (size_t j = 0; j < child_head.size(); ++j) {
                    Term* b_arg = substitute_term(th, c.body[k].args[j], rename);
                    constraints.push_back(th.mk_eq(b_arg, child_head[j]));
                }
            }
            out_head_args.clear();
            if (c.head.has_value()) {
                out_head_args.reserve(c.head->args.size());
                for (Term* ha : c.head->args) {
                    out_head_args.push_back(substitute_term(th, ha, rename));
                }
                if (populate_instances && !node_head_terms.count(nid)) {
                    node_head_terms.emplace(nid, std::make_pair(c.head->rel_id, out_head_args));
                }
            }
            if (memoize_dag) {
                memo_head.emplace(nid, out_head_args);
            }
            return true;
        };

        std::vector<Term*> root_head;
        if (!unfold(cex.root, root_head)) return false;

        std::vector<Term*> size_axioms;
        collect_dt_size_axioms(th, constraints, size_axioms);

        ChcWorkerSolver worker(th, wmode, 0, timeout, sat_solver);
        for (Term* f : constraints) worker.assert_formula(f);
        for (Term* ax : size_axioms) worker.assert_formula(ax);

        LBool r = worker.check_sat();
        std::unique_ptr<ChcWorkerSolver> under_worker;
        ChcWorkerSolver* model_worker = &worker;
        if (r == LBool::UNKNOWN) {
            Term* full_conj = mk_conj(th, constraints);
            if (Term* under = try_underapprox_array_foralls_for_sat(th, full_conj)) {
                under_worker = std::make_unique<ChcWorkerSolver>(
                    th, wmode, 0, timeout, sat_solver);
                under_worker->assert_formula(under);
                for (Term* ax : size_axioms) under_worker->assert_formula(ax);
                if (under_worker->check_sat() == LBool::SAT) {
                    r = LBool::SAT;
                    model_worker = under_worker.get();
                }
            }
        }
        if (r != LBool::SAT) {
            out_error = "Counterexample semantic check failed (expected sat, got " +
                        std::string(lbool_to_string(r)) + ")";
            return false;
        }

        if (populate_instances) {
            for (CexNode& pn : populate_instances->nodes) {
                pn.head_instance.reset();
                pn.model_subst.clear();
            }
            for (const auto& [nid, r_args] : node_head_terms) {
                if (nid >= populate_instances->nodes.size()) continue;
                const uint32_t rid = r_args.first;
                if (rid >= prob.rels.size()) continue;
                const auto& expected_sorts = prob.rels[rid].arg_sorts;
                if (r_args.second.size() != expected_sorts.size()) continue;
                std::vector<Term*> ground_args;
                ground_args.reserve(r_args.second.size());
                bool all_ok = true;
                for (size_t j = 0; j < r_args.second.size(); ++j) {
                    Term* ev = model_worker->eval(r_args.second[j]);
                    if (!ev || !ev->free_vars().empty() ||
                        !ev->sort()->real_sort()->equals_sort(expected_sorts[j]->real_sort())) {
                        all_ok = false;
                        break;
                    }
                    ground_args.push_back(ev);
                }
                if (all_ok) {
                    populate_instances->nodes[nid].head_instance = RelApp{rid, std::move(ground_args)};
                }
            }
            for (const auto& [nid, ren] : node_var_renames) {
                if (nid >= populate_instances->nodes.size()) continue;
                auto& dst = populate_instances->nodes[nid].model_subst;
                for (const auto& [orig_v, fresh_t] : ren) {
                    Term* ev = model_worker->eval(fresh_t);
                    if (ev && ev->free_vars().empty() &&
                        ev->sort()->real_sort()->equals_sort(orig_v->sort()->real_sort())) {
                        dst[orig_v] = ev;
                    }
                }
            }
        }
        return true;
    };

    bool had_shared = false;
    if (run_semantic_check(/*memoize_dag=*/true, had_shared)) {
        return true;
    }
    if (had_shared && !(timeout && timeout->is_termination_requested())) {
        std::string dag_err = out_error;
        out_error.clear();
        bool dummy = false;
        if (run_semantic_check(/*memoize_dag=*/false, dummy)) {
            return true;
        }
        if (out_error.empty()) out_error = std::move(dag_err);
    }
    return false;
}

} // namespace helix::chc
