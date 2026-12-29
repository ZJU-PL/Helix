#include "induct/induct_solver.hpp"

#include "induct/induct_analyze.hpp"
#include "induct/induct_internal.hpp"
#include "induct/induct_oracle.hpp"
#include "logic/function_symbol.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"

#include <algorithm>
#include <array>
#include <cstdint>
#include <limits>
#include <optional>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace helix::induct {

using detail::mk_int_const;
using detail::unwrap_annot;

namespace {

Term* replace_ground_terms(Theory& th,
                           Term* root,
                           const std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq>& repl) {
    if (!root || repl.empty()) return root;
    return transform_term(th, root, [&](Term* t) -> Term* {
        if (auto it = repl.find(t); it != repl.end()) return it->second;
        return t;
    });
}

size_t count_exact_subterm_occ(const Term* root, const Term* needle, size_t cap = 8) {
    if (!root || !needle) return 0;
    size_t cnt = 0;
    std::vector<const Term*> stk{root};
    size_t steps = 0;
    while (!stk.empty() && cnt < cap && steps < 512) {
        const Term* cur = stk.back();
        stk.pop_back();
        if (!cur) continue;
        ++steps;
        if (cur == needle) {
            ++cnt;
            continue;
        }
        if (cur->is_application()) {
            for (Term* p : cur->as_app()->parameters()) stk.push_back(p);
        } else if (cur->is_annotated()) {
            stk.push_back(cur->as_annot()->subterm());
        } else if (cur->is_match()) {
            stk.push_back(cur->as_match()->data_term());
            for (const auto& c : cur->as_match()->cases()) stk.push_back(c.body);
        }
    }
    return cnt;
}

Term* replace_nth_occurrence(Theory& th, Term* cur, Term* needle, Term* repl,
                             size_t target_occ, size_t& seen_occ) {
    if (!cur) return cur;
    if (cur == needle) {
        if (seen_occ++ == target_occ) return repl;
        return cur;
    }
    if (cur->is_annotated()) {
        Term* ns = replace_nth_occurrence(th, cur->as_annot()->subterm(), needle, repl, target_occ, seen_occ);
        return (ns == cur->as_annot()->subterm()) ? cur : ns;
    }
    if (cur->is_application()) {
        auto* app = cur->as_app();
        std::vector<Term*> np;
        np.reserve(app->num_params());
        bool changed = false;
        for (Term* p : app->parameters()) {
            Term* np_i = replace_nth_occurrence(th, p, needle, repl, target_occ, seen_occ);
            if (np_i != p) changed = true;
            np.push_back(np_i);
        }
        return changed ? static_cast<Term*>(th.term(app->function(), np)) : cur;
    }
    return cur;
}


void collect_inductive_skolems_in_term(const Term* root,
                                       bool allow_adt,
                                       bool allow_int,
                                       std::vector<Term*>& out) {
    if (!root) return;
    std::unordered_set<const Term*> vis;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen(out.begin(), out.end());
    std::vector<const Term*> stk{root};
    while (!stk.empty()) {
        const Term* cur = stk.back();
        stk.pop_back();
        if (!cur || !vis.insert(cur).second) continue;
        if (cur->is_application()) {
            const auto* app = cur->as_app();
            if (app->num_params() == 0 && app->function()->is_uninterpreted() &&
                !app->function()->is_constructor() && !app->function()->is_defined()) {
                Sort* rs = cur->sort()->real_sort();
                if ((allow_adt && GoalExtractor::is_inductive_adt_sort(rs)) ||
                    (allow_int && rs->is_int_sort())) {
                    Term* mt = const_cast<Term*>(cur);
                    if (seen.insert(mt).second) out.push_back(mt);
                }
            }
            for (Term* p : app->parameters()) stk.push_back(p);
        } else if (cur->is_annotated()) {
            stk.push_back(cur->as_annot()->subterm());
        } else if (cur->is_let()) {
            for (Term* v : cur->as_let()->values()) stk.push_back(v);
            stk.push_back(cur->as_let()->subterm());
        } else if (cur->is_match()) {
            stk.push_back(cur->as_match()->data_term());
            for (const auto& c : cur->as_match()->cases()) stk.push_back(c.body);
        }
    }
}

bool contains_term_var(const Term* root, const TermVariable* target) {
    if (!root || !target) return false;
    compute_free_vars(root);
    for (TermVariable* fv : root->free_vars()) {
        if (fv == target) return true;
    }
    return false;
}


bool match_term_pattern(Term* pat, Term* target,
                        const std::unordered_set<TermVariable*>& pat_vars,
                        std::unordered_map<TermVariable*, Term*>& out_subst) {
    pat = unwrap_annot(pat);
    target = unwrap_annot(target);
    if (!pat || !target) return false;
    if (pat->is_variable()) {
        TermVariable* pv = pat->as_var();
        if (pat_vars.count(pv)) {
            if (!pv->sort()->real_sort()->equals_sort(target->sort()->real_sort())) return false;
            auto it = out_subst.find(pv);
            if (it != out_subst.end()) return it->second == target;
            out_subst[pv] = target;
            return true;
        }
        return pat == target;
    }
    if (pat->is_application() && target->is_application()) {
        auto* pa = pat->as_app();
        auto* ta = target->as_app();
        if (pa->function() != ta->function() || pa->num_params() != ta->num_params()) return false;
        for (size_t i = 0; i < pa->num_params(); ++i) {
            if (!match_term_pattern(pa->parameters()[i], ta->parameters()[i], pat_vars, out_subst)) {
                return false;
            }
        }
        return true;
    }
    return pat == target;
}

struct QuantCtorRule {
    Term* lhs = nullptr;
    Term* rhs = nullptr;
    std::unordered_set<TermVariable*> vars;
};

void extract_quant_ctor_rules(std::span<Term* const> axioms, std::vector<QuantCtorRule>& out) {
    for (Term* raw : axioms) {
        Term* cur = unwrap_annot(raw);
        if (!cur || !cur->is_quantified() || !cur->as_quant()->is_forall()) continue;
        std::unordered_set<TermVariable*> qvars;
        while (cur && cur->is_quantified() && cur->as_quant()->is_forall()) {
            for (TermVariable* v : cur->as_quant()->variables()) qvars.insert(v);
            cur = unwrap_annot(cur->as_quant()->subformula());
        }
        if (!cur || !cur->is_application()) continue;
        auto* app = cur->as_app();
        if (app->function()->name() != smtlib::EQUALS || app->num_params() != 2) continue;
        Term* a = unwrap_annot(app->parameters()[0]);
        Term* b = unwrap_annot(app->parameters()[1]);
        auto try_dir = [&](Term* l, Term* r) {
            if (!l || !l->is_application()) return;
            auto* la = l->as_app();
            if (!la->function()->is_uninterpreted() || la->num_params() == 0) return;
            bool has_ctor_arg = false;
            for (Term* p : la->parameters()) {
                Term* sp = unwrap_annot(p);
                if (sp && sp->is_application() && sp->as_app()->function()->is_constructor()) {
                    has_ctor_arg = true;
                    break;
                }
            }
            if (has_ctor_arg) {
                out.push_back(QuantCtorRule{l, r, qvars});
            }
        };
        try_dir(a, b);
        try_dir(b, a);
    }
}

Term* unfold_once_with_rules(Theory& th, Term* root, const std::vector<QuantCtorRule>& rules) {
    if (!root || rules.empty()) return root;
    return transform_term(th, root, [&](Term* t) -> Term* {
        if (!t || !t->is_application()) return t;
        for (const QuantCtorRule& rule : rules) {
            std::unordered_map<TermVariable*, Term*> sub;
            if (match_term_pattern(rule.lhs, t, rule.vars, sub)) {
                return substitute_term(th, rule.rhs, sub);
            }
        }
        return t;
    });
}

void count_compound_adt_subterms(const Term* root,
                                 std::unordered_map<Term*, uint32_t, TermPtrHash, TermPtrEq>& counts) {
    if (!root) return;
    std::vector<const Term*> stk{root};
    size_t visited = 0;
    while (!stk.empty() && visited < 512) {
        const Term* cur = stk.back();
        stk.pop_back();
        if (!cur) continue;
        ++visited;
        if (cur->is_application()) {
            const auto* app = cur->as_app();
            if (app->num_params() > 0 && app->function()->is_uninterpreted() &&
                !app->function()->is_constructor()) {
                Sort* rs = cur->sort()->real_sort();
                if (GoalExtractor::is_inductive_adt_sort(rs)) {
                    compute_free_vars(cur);
                    if (is_closed(cur)) {
                        ++counts[const_cast<Term*>(cur)];
                    }
                }
            }
            for (Term* p : app->parameters()) stk.push_back(p);
        } else if (cur->is_annotated()) {
            stk.push_back(cur->as_annot()->subterm());
        }
    }
}

void collect_funs_in_term(const Term* root,
                          std::unordered_set<FunctionSymbol*>& out_funs) {
    if (!root) return;
    std::unordered_set<const Term*> vis;
    std::vector<const Term*> stk{root};
    while (!stk.empty()) {
        const Term* t = stk.back();
        stk.pop_back();
        if (!t || !vis.insert(t).second) continue;
        if (t->is_application()) {
            const auto* app = t->as_app();
            FunctionSymbol* fn = app->function();
            if (fn && fn->is_uninterpreted() && !fn->is_constructor() &&
                !fn->is_selector() && !fn->is_tester() && !fn->is_defined()) {
                out_funs.insert(fn);
            }
            for (Term* p : app->parameters()) stk.push_back(p);
        } else if (t->is_annotated()) {
            stk.push_back(t->as_annot()->subterm());
        } else if (t->is_quantified()) {
            stk.push_back(t->as_quant()->subformula());
        } else if (t->is_let()) {
            for (Term* v : t->as_let()->values()) stk.push_back(v);
            stk.push_back(t->as_let()->subterm());
        } else if (t->is_match()) {
            stk.push_back(t->as_match()->data_term());
            for (const auto& c : t->as_match()->cases()) stk.push_back(c.body);
        }
    }
}

void collect_inductive_adt_sorts_in_term(const Term* root,
                                         std::vector<Sort*>& out_sorts) {
    if (!root) return;
    std::unordered_set<const Term*> vis;
    std::vector<const Term*> stk{root};
    auto add_sort = [&](Sort* s) {
        if (!s) return;
        Sort* rs = s->real_sort();
        if (!GoalExtractor::is_inductive_adt_sort(rs)) return;
        for (Sort* ex : out_sorts) {
            if (ex->equals_sort(rs)) return;
        }
        out_sorts.push_back(rs);
    };
    while (!stk.empty()) {
        const Term* t = stk.back();
        stk.pop_back();
        if (!t || !vis.insert(t).second) continue;
        add_sort(t->sort());
        if (t->is_application()) {
            for (Term* p : t->as_app()->parameters()) stk.push_back(p);
        } else if (t->is_annotated()) {
            stk.push_back(t->as_annot()->subterm());
        } else if (t->is_quantified()) {
            for (TermVariable* v : t->as_quant()->variables()) add_sort(v->sort());
            stk.push_back(t->as_quant()->subformula());
        } else if (t->is_let()) {
            for (Term* v : t->as_let()->values()) stk.push_back(v);
            stk.push_back(t->as_let()->subterm());
        } else if (t->is_match()) {
            stk.push_back(t->as_match()->data_term());
            for (const auto& c : t->as_match()->cases()) stk.push_back(c.body);
        }
    }
}

// Strict structural constructor-subterm check: `sub` is a proper descendant of `sup`
// reachable exclusively through datatype constructor arguments.

void collect_calls_of_fun(Term* root, const FunctionSymbol* fn,
                          std::vector<std::vector<Term*>>& out_calls) {
    if (!root || !fn) return;
    std::unordered_set<Term*> vis;
    std::vector<Term*> stk{root};
    while (!stk.empty() && out_calls.size() < 4) {
        Term* cur = unwrap_annot(stk.back());
        stk.pop_back();
        if (!cur || !vis.insert(cur).second) continue;
        if (cur->is_application()) {
            auto* app = cur->as_app();
            if (app->function() == fn) {
                std::vector<Term*> args;
                args.reserve(app->num_params());
                for (Term* p : app->parameters()) args.push_back(unwrap_annot(p));
                bool dup = false;
                for (const auto& ex : out_calls) {
                    if (ex == args) { dup = true; break; }
                }
                if (!dup) out_calls.push_back(std::move(args));
            }
            for (Term* p : app->parameters()) stk.push_back(p);
        } else if (cur->is_quantified()) {
            stk.push_back(cur->as_quant()->subformula());
        } else if (cur->is_let()) {
            for (Term* v : cur->as_let()->values()) stk.push_back(v);
            stk.push_back(cur->as_let()->subterm());
        } else if (cur->is_match()) {
            stk.push_back(cur->as_match()->data_term());
            for (const auto& mc : cur->as_match()->cases()) stk.push_back(mc.body);
        }
    }
}

void collect_param_int_bounds_from_formula(Theory& th, Term* formula,
                                           const std::unordered_set<TermVariable*>& param_set,
                                           std::vector<Term*>& out_guards) {
    std::vector<IntBoundHint> hints;
    GoalExtractor::extract_int_bounds_from_disj(th, formula, hints);
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen(out_guards.begin(), out_guards.end());
    for (const auto& bh : hints) {
        if (!bh.target || !bh.target->is_variable() || !param_set.count(bh.target->as_var())) continue;
        if (!bh.bound_term) continue;
        compute_free_vars(bh.bound_term);
        bool ok = true;
        for (TermVariable* fv : bh.bound_term->free_vars()) {
            if (!param_set.count(fv)) { ok = false; break; }
        }
        if (!ok) continue;
        Term* g = bh.is_lower
                      ? th.term(smtlib::GEQ, std::array<Term*, 2>{bh.target, bh.bound_term})
                      : th.term(smtlib::LEQ, std::array<Term*, 2>{bh.target, bh.bound_term});
        if (seen.insert(g).second) out_guards.push_back(g);
    }
}


Term* build_subgoal_trace_formula(Theory& th, std::span<Term* const> step_hyps, Term* conclusion) {
    if (!conclusion) return th.true_term();
    std::vector<Term*> hyps;
    hyps.reserve(step_hyps.size());
    for (Term* h : step_hyps) {
        if (h && h != th.true_term()) hyps.push_back(h);
    }
    if (hyps.empty()) return conclusion;
    Term* lhs = (hyps.size() == 1) ? hyps[0] : static_cast<Term*>(th.mk_and(hyps));
    return th.mk_implies(lhs, conclusion);
}

} // namespace

Term* InductSolver::mk_fresh_skolem(Theory& th, std::string_view prefix, Sort* sort) {
    std::string name = "@ind_";
    name.append(prefix);
    name.push_back('_');
    name.append(std::to_string(skolem_ctr_++));
    FunctionSymbol* fn = th.get_or_create_fresh_aux_fun(name, {}, sort->real_sort());
    return th.term(fn);
}

LBool InductSolver::discharge_subgoal(Theory& th,
                                      InductOracle& oracle,
                                      const ActivePositionAnalyzer& active,
                                      const AxiomBundle& axioms,
                                      std::span<Term* const> step_hyps,
                                      std::span<Term* const> extra_nested_skolems,
                                      std::span<Term* const> excluded_nested_skolems,
                                      Term* conclusion_formula,
                                      uint32_t depth,
                                      uint32_t max_depth_limit,
                                      int64_t subgoal_timeout_ms,
                                      std::vector<SubgoalRecord>& out_trace,
                                      std::string_view subgoal_label) {
    if (oracle.budget_exhausted()) return LBool::UNKNOWN;

    std::vector<Term*> extra;
    extra.reserve(step_hyps.size() + 2);
    for (Term* h : step_hyps) {
        if (h && h != th.true_term()) extra.push_back(h);
    }
    extra.push_back(util_not(th, conclusion_formula));

    auto record_subgoal = [&](const AxiomBundle& ax_b, std::span<Term* const> ex_t, bool unfold,
                              std::string_view lbl) {
        SubgoalRecord rec;
        rec.axioms = ax_b.terms;
        rec.axiom_indices = ax_b.input_indices;
        rec.axiom_lemma_ids = ax_b.lemma_ids;
        rec.extra_asserts.assign(ex_t.begin(), ex_t.end());
        rec.extra_indices.assign(ex_t.size(), SubgoalRecord::kSyntheticIdx);
        rec.extra_lemma_ids.assign(ex_t.size(), -1);
        rec.emit_unfold_hints = unfold;
        if (cfg_.enable_proof_trace) {
            rec.trace_label = lbl.empty() ? "subgoal" : std::string(lbl);
            rec.trace_formula = build_subgoal_trace_formula(th, step_hyps, conclusion_formula);
        }
        out_trace.push_back(std::move(rec));
    };

    LBool res = oracle.check_unsat(axioms.terms, extra, subgoal_timeout_ms, /*emit_unfold_hints=*/true);
    if (res == LBool::UNSAT) {
        record_subgoal(axioms, extra, /*unfold=*/true, subgoal_label);
        return LBool::UNSAT;
    }
    if (res == LBool::SAT) {
        return res;
    }
    if (depth >= max_depth_limit || oracle.budget_exhausted()) {
        return LBool::UNKNOWN;
    }

    // Collect candidate nested induction Skolems, EXCLUDING constructor recursive args (which already have IH)!
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> excl(
        excluded_nested_skolems.begin(), excluded_nested_skolems.end());
    std::vector<Term*> raw_sks(extra_nested_skolems.begin(), extra_nested_skolems.end());
    collect_inductive_skolems_in_term(
        conclusion_formula, cfg_.enable_adt_induction, cfg_.enable_int_induction, raw_sks);
    std::vector<Term*> nested_sks;
    for (Term* s : raw_sks) {
        if (!excl.count(s)) nested_sks.push_back(s);
    }

    AxiomBundle nested_axioms = axioms;
    for (Term* h : step_hyps) {
        if (h && h != th.true_term()) nested_axioms.push(h, SubgoalRecord::kSyntheticIdx, -1);
    }

    if (!nested_sks.empty()) {
        ++stats_.nested_attempts;

        GoalProblem sub_prob;
        sub_prob.axioms = nested_axioms.terms;
        sub_prob.conjecture_body = conclusion_formula;
        sub_prob.skolem_consts = nested_sks;
        GoalExtractor::extract_int_bounds(th, step_hyps, sub_prob.int_bounds);
        GoalExtractor::extract_int_bounds_from_disj(th, conclusion_formula, sub_prob.int_bounds);

        auto ranked = active.rank_targets(sub_prob, cfg_.enable_adt_induction, cfg_.enable_int_induction,
                                          /*allow_subterms=*/false);
        const size_t max_nested_targets = std::min<size_t>(ranked.size(), 2);
        for (size_t ti = 0; ti < max_nested_targets; ++ti) {
            if (oracle.budget_exhausted()) return LBool::UNKNOWN;
            Term* target_sk = ranked[ti].term;
            TermVariable* nested_v = th.create_fresh_term_variable("ind_n", target_sk->sort()->real_sort());
            std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> repl;
            repl[target_sk] = nested_v;
            Term* nested_body = replace_ground_terms(th, conclusion_formula, repl);
            if (!contains_term_var(nested_body, nested_v)) continue;

            std::vector<IntBoundHint> nbounds;
            for (const auto& bh : sub_prob.int_bounds) {
                IntBoundHint nbh = bh;
                if (nbh.target == target_sk) nbh.target = nested_v;
                nbounds.push_back(nbh);
            }

            ProvedLemma nested_lemma;
            if (prove_by_induction(th, oracle, active, nested_axioms, nested_v, {},
                                   nested_body, nbounds, depth + 1, max_depth_limit, subgoal_timeout_ms, nested_lemma)) {
                std::vector<Term*> verify_extra = extra;
                verify_extra.push_back(nested_lemma.universal_lemma);
                if (nested_lemma.universal_lemma && nested_lemma.universal_lemma->is_quantified()) {
                    auto* q = nested_lemma.universal_lemma->as_quant();
                    if (q->variables().size() == 1) {
                        std::unordered_map<TermVariable*, Term*> sm{{q->variables()[0], target_sk}};
                        verify_extra.push_back(substitute_term(th, q->subformula(), sm));
                    }
                }
                if (oracle.check_unsat(axioms.terms, verify_extra, subgoal_timeout_ms,
                                       /*emit_unfold_hints=*/false) == LBool::UNSAT) {
                    for (auto& sr : nested_lemma.subgoals) {
                        if (cfg_.enable_proof_trace && !subgoal_label.empty()) {
                            sr.trace_label = std::string(subgoal_label) + "_nested_" + sr.trace_label;
                        }
                        out_trace.push_back(std::move(sr));
                    }
                    std::string comb_lbl = subgoal_label.empty()
                                               ? "nested_combine"
                                               : (std::string(subgoal_label) + "_combine");
                    record_subgoal(axioms, verify_extra, /*unfold=*/false, comb_lbl);
                    return LBool::UNSAT;
                }
            }
        }
    }

    // Reverse-IH + 1-step Constructor-Axiom Unfolding + Common Active Subterm Generalization:
    if (cfg_.enable_adt_induction && cfg_.enable_subterm_ind &&
        depth < max_depth_limit && !oracle.budget_exhausted() && axioms.size() <= 32) {
        Term* raw_concl = unwrap_annot(conclusion_formula);
        if (raw_concl && raw_concl->is_application() &&
            raw_concl->as_app()->function()->name() == smtlib::EQUALS &&
            raw_concl->as_app()->num_params() == 2) {
            std::vector<QuantCtorRule> rules;
            extract_quant_ctor_rules(axioms.terms, rules);
            Term* unfolded = unfold_once_with_rules(th, raw_concl, rules);
            Term* ua = unwrap_annot(unfolded->as_app()->parameters()[0]);
            Term* ub = unwrap_annot(unfolded->as_app()->parameters()[1]);

            std::vector<Term*> gen_candidates;
            if (unfolded != raw_concl) gen_candidates.push_back(unfolded);

            for (Term* h : step_hyps) {
                Term* sh = unwrap_annot(h);
                if (!sh || !sh->is_application() ||
                    sh->as_app()->function()->name() != smtlib::EQUALS ||
                    sh->as_app()->num_params() != 2) {
                    continue;
                }
                Term* hl = unwrap_annot(sh->as_app()->parameters()[0]);
                Term* hr = unwrap_annot(sh->as_app()->parameters()[1]);
                auto try_rev_ih = [&](Term* sk_side, Term* comp_side) {
                    if (!excl.count(sk_side) || !comp_side->is_application() ||
                        comp_side->as_app()->num_params() == 0) {
                        return;
                    }
                    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> rmap{{sk_side, comp_side}};
                    Term* nb = replace_ground_terms(th, ub, rmap);
                    if (nb != ub) gen_candidates.push_back(th.mk_eq(ua, nb));
                    Term* na = replace_ground_terms(th, ua, rmap);
                    if (na != ua) gen_candidates.push_back(th.mk_eq(na, ub));
                };
                try_rev_ih(hr, hl);
                try_rev_ih(hl, hr);
            }

            std::unordered_set<Term*, TermPtrHash, TermPtrEq> tried_gen_sub;
            for (Term* gc : gen_candidates) {
                if (oracle.budget_exhausted()) break;
                std::unordered_map<Term*, uint32_t, TermPtrHash, TermPtrEq> sub_counts;
                count_compound_adt_subterms(gc, sub_counts);
                std::vector<std::pair<Term*, uint32_t>> repeated;
                for (const auto& [st, cnt] : sub_counts) {
                    if (cnt >= 2 && tried_gen_sub.insert(st).second) {
                        repeated.emplace_back(st, cnt);
                    }
                }
                std::sort(repeated.begin(), repeated.end(), [](const auto& a, const auto& b) {
                    if (a.second != b.second) return a.second > b.second;
                    return a.first->id() < b.first->id();
                });
                const size_t lim = std::min<size_t>(repeated.size(), 2);
                for (size_t ri = 0; ri < lim && !oracle.budget_exhausted(); ++ri) {
                    Term* common_st = repeated[ri].first;
                    TermVariable* zv = th.create_fresh_term_variable("ind_g", common_st->sort()->real_sort());
                    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> repl{{common_st, zv}};
                    Term* gen_body = replace_ground_terms(th, gc, repl);
                    if (!contains_term_var(gen_body, zv)) continue;
                    ++stats_.nested_attempts;
                    ProvedLemma gen_lemma;
                    if (prove_by_induction(th, oracle, active, axioms, zv, {}, gen_body, {},
                                           depth + 1, max_depth_limit, subgoal_timeout_ms, gen_lemma)) {
                        std::vector<Term*> verify_extra = extra;
                        verify_extra.push_back(gen_lemma.universal_lemma);
                        if (gen_lemma.universal_lemma && gen_lemma.universal_lemma->is_quantified()) {
                            auto* q = gen_lemma.universal_lemma->as_quant();
                            if (q->variables().size() == 1) {
                                std::unordered_map<TermVariable*, Term*> sm{{q->variables()[0], common_st}};
                                verify_extra.push_back(substitute_term(th, q->subformula(), sm));
                            }
                        }
                        if (oracle.check_unsat(axioms.terms, verify_extra, subgoal_timeout_ms,
                                               /*emit_unfold_hints=*/false) == LBool::UNSAT) {
                            for (auto& sr : gen_lemma.subgoals) {
                                if (cfg_.enable_proof_trace && !subgoal_label.empty()) {
                                    sr.trace_label = std::string(subgoal_label) + "_gen_" + sr.trace_label;
                                }
                                out_trace.push_back(std::move(sr));
                            }
                            std::string comb_lbl = subgoal_label.empty()
                                                       ? "gen_combine"
                                                       : (std::string(subgoal_label) + "_gen_combine");
                            record_subgoal(axioms, verify_extra, /*unfold=*/false, comb_lbl);
                            return LBool::UNSAT;
                        }
                    }
                }
            }
        }
    }
    return LBool::UNKNOWN;
}


LBool InductSolver::solve(HelixSolver& parent_solver,
                          std::span<Term* const> assertions,
                          std::span<const RecFunDef> rec_defs,
                          std::span<Term* const> rec_axioms,
                          TimeoutHandler* timeout) {
    stats_ = InductStats{};
    used_assertion_indices_.clear();
    proved_lemmas_.clear();
    proof_trace_.clear();
    if (assertions.empty()) return LBool::UNKNOWN;

    Theory& th = parent_solver.theory();

    std::vector<GoalProblem> goals = GoalExtractor::extract(th, assertions, rec_axioms);
    if (goals.empty()) return LBool::UNKNOWN;

    // Map each `rec_defs[r]` to its originating 0-based assertion index in `assertions`.
    std::vector<uint32_t> rec_def_assert_indices(rec_defs.size(), SubgoalRecord::kSyntheticIdx);
    {
        std::unordered_map<const Term*, uint32_t> term_to_idx;
        for (size_t i = 0; i < assertions.size(); ++i) {
            if (!assertions[i]) continue;
            term_to_idx[assertions[i]] = static_cast<uint32_t>(i);
            term_to_idx[unwrap_annot(assertions[i])] = static_cast<uint32_t>(i);
        }
        for (size_t r = 0; r < rec_defs.size() && r < rec_axioms.size(); ++r) {
            if (!rec_axioms[r]) continue;
            if (auto it = term_to_idx.find(unwrap_annot(rec_axioms[r])); it != term_to_idx.end()) {
                rec_def_assert_indices[r] = it->second;
            }
        }
    }

    InductOracle oracle(parent_solver, rec_defs, timeout, cfg_, stats_, rec_def_assert_indices, rec_axioms);

    ActivePositionAnalyzer active;
    active.analyze(rec_defs, assertions);

    std::vector<ProvedLemma> stage25_lemmas;

    auto make_goal_axioms = [](const GoalProblem& gp, std::span<const ProvedLemma> extra_lems) {
        AxiomBundle ab;
        ab.terms.reserve(gp.axioms.size() + extra_lems.size());
        ab.input_indices.reserve(gp.axioms.size() + extra_lems.size());
        ab.lemma_ids.reserve(gp.axioms.size() + extra_lems.size());
        for (size_t i = 0; i < gp.axioms.size(); ++i) {
            uint32_t in_idx = (i < gp.axiom_indices.size()) ? gp.axiom_indices[i] : SubgoalRecord::kSyntheticIdx;
            ab.push(gp.axioms[i], in_idx, -1);
        }
        for (size_t li = 0; li < extra_lems.size(); ++li) {
            if (extra_lems[li].universal_lemma) {
                ab.push(extra_lems[li].universal_lemma, SubgoalRecord::kSyntheticIdx, static_cast<int32_t>(li));
            }
        }
        return ab;
    };

    auto finalize_proved_goal = [&](const GoalProblem& gp,
                                    const ProvedLemma& main_lem,
                                    std::span<Term* const> verify_extra,
                                    std::span<const uint32_t> verify_extra_indices,
                                    std::span<const int32_t> verify_extra_lids) -> bool {
        ++stats_.soundness_checks;
        if (oracle.check_unsat(gp.axioms, verify_extra,
                               std::max<int64_t>(cfg_.subgoal_timeout_ms, 500),
                               /*emit_unfold_hints=*/false) != LBool::UNSAT) {
            return false;
        }
        stats_.proved = true;
        if (main_lem.universal_lemma) proved_lemmas_.push_back(main_lem.universal_lemma);

        SubgoalRecord final_rec;
        final_rec.axioms = gp.axioms;
        final_rec.axiom_indices = gp.axiom_indices;
        final_rec.axiom_lemma_ids.assign(gp.axioms.size(), -1);
        final_rec.extra_asserts.assign(verify_extra.begin(), verify_extra.end());
        final_rec.extra_indices.assign(verify_extra_indices.begin(), verify_extra_indices.end());
        final_rec.extra_lemma_ids.assign(verify_extra_lids.begin(), verify_extra_lids.end());
        final_rec.emit_unfold_hints = false;

        finalize_used_assertion_indices(oracle, final_rec, main_lem, stage25_lemmas, assertions);
        return true;
    };

    auto run_pass = [&](int64_t subgoal_ms, uint32_t max_depth_limit,
                        size_t max_targets_per_goal, size_t max_variants_per_target,
                        std::span<const ProvedLemma> extra_lemmas = {}) -> bool {
        for (const GoalProblem& gp : goals) {
            if (oracle.budget_exhausted() || stats_.candidates_tried >= cfg_.max_candidates) break;
            if (!gp.conjecture_body) continue;

            AxiomBundle eff_axioms = make_goal_axioms(gp, extra_lemmas);

            std::vector<InductionTarget> targets =
                active.rank_targets(gp, cfg_.enable_adt_induction, cfg_.enable_int_induction,
                                    cfg_.enable_subterm_ind);
            if (targets.empty()) continue;

            const size_t t_limit = std::min(targets.size(), max_targets_per_goal);
            for (size_t ti = 0; ti < t_limit; ++ti) {
                const InductionTarget& tgt = targets[ti];
                if (oracle.budget_exhausted() || stats_.candidates_tried >= cfg_.max_candidates) break;

                struct Variant {
                    TermVariable* ind_var = nullptr;
                    std::vector<TermVariable*> gen_vars;
                    std::vector<Term*> orig_gen_terms;
                    Term* body = nullptr;
                    std::vector<IntBoundHint> bounds;
                };
                std::vector<Variant> variants;

                if (tgt.is_var) {
                    Variant v;
                    v.ind_var = tgt.term->as_var();
                    v.body = gp.conjecture_body;
                    for (TermVariable* uv : gp.universal_vars) {
                        if (uv != v.ind_var) v.gen_vars.push_back(uv);
                    }
                    v.bounds = gp.int_bounds;
                    variants.push_back(std::move(v));
                } else {
                    std::vector<Term*> other_sks;
                    if (cfg_.enable_skolem_gen && !tgt.is_subterm) {
                        for (Term* sk : gp.skolem_consts) {
                            if (sk == tgt.term) continue;
                            TermVariable* dummy = th.create_fresh_term_variable("chk", sk->sort()->real_sort());
                            std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> probe2{{sk, dummy}};
                            if (contains_term_var(replace_ground_terms(th, gp.conjecture_body, probe2), dummy)) {
                                other_sks.push_back(sk);
                                if (other_sks.size() >= 5) break;
                            }
                        }
                    }

                    auto make_sk_variant = [&](std::span<Term* const> gen_list) {
                        Variant v;
                        v.ind_var = th.create_fresh_term_variable("ind_x", tgt.sort);
                        std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> repl;
                        repl[tgt.term] = v.ind_var;
                        for (size_t i = 0; i < gen_list.size(); ++i) {
                            TermVariable* gv = th.create_fresh_term_variable(
                                "ind_y" + std::to_string(i), gen_list[i]->sort()->real_sort());
                            v.gen_vars.push_back(gv);
                            v.orig_gen_terms.push_back(gen_list[i]);
                            repl[gen_list[i]] = gv;
                        }
                        v.body = replace_ground_terms(th, gp.conjecture_body, repl);
                        for (const auto& bh : gp.int_bounds) {
                            IntBoundHint nbh = bh;
                            if (auto it = repl.find(bh.target); it != repl.end()) nbh.target = it->second;
                            if (nbh.bound_term) nbh.bound_term = replace_ground_terms(th, nbh.bound_term, repl);
                            v.bounds.push_back(nbh);
                        }
                        if (contains_term_var(v.body, v.ind_var)) {
                            variants.push_back(std::move(v));
                        }
                    };

                    if (!other_sks.empty()) {
                        make_sk_variant(other_sks);
                    }
                    make_sk_variant({});
                    if (other_sks.size() >= 2 && other_sks.size() <= 3) {
                        for (Term* osk : other_sks) {
                            Term* one[1] = {osk};
                            make_sk_variant(one);
                        }
                    }
                    if (tgt.is_subterm) {
                        const size_t n_occ = count_exact_subterm_occ(gp.conjecture_body, tgt.term, 4);
                        if (n_occ >= 2 && n_occ <= 3) {
                            const size_t try_occs = std::min<size_t>(n_occ, 2);
                            for (size_t occ = 0; occ < try_occs; ++occ) {
                                Variant pv;
                                pv.ind_var = th.create_fresh_term_variable("ind_p", tgt.sort);
                                size_t seen_occ = 0;
                                pv.body = replace_nth_occurrence(th, gp.conjecture_body, tgt.term, pv.ind_var, occ, seen_occ);
                                if (contains_term_var(pv.body, pv.ind_var)) {
                                    variants.push_back(std::move(pv));
                                }
                            }
                        }
                    }
                }

                const size_t v_limit = std::min(variants.size(), max_variants_per_target);
                for (size_t vi = 0; vi < v_limit; ++vi) {
                    const Variant& v = variants[vi];
                    if (oracle.budget_exhausted() || stats_.candidates_tried >= cfg_.max_candidates) break;
                    ++stats_.candidates_tried;

                    ProvedLemma lemma;
                    if (!prove_by_induction(th, oracle, active, eff_axioms,
                                            v.ind_var, v.gen_vars, v.body, v.bounds,
                                            /*depth=*/1, max_depth_limit, subgoal_ms, lemma)) {
                        continue;
                    }
                    if (!lemma.universal_lemma) continue;

                    std::vector<Term*> verify_extra;
                    std::vector<uint32_t> verify_idxs;
                    std::vector<int32_t> verify_lids;
                    for (size_t li = 0; li < extra_lemmas.size(); ++li) {
                        if (!extra_lemmas[li].universal_lemma) continue;
                        verify_extra.push_back(extra_lemmas[li].universal_lemma);
                        verify_idxs.push_back(SubgoalRecord::kSyntheticIdx);
                        verify_lids.push_back(static_cast<int32_t>(li));
                    }
                    const int32_t main_lid = static_cast<int32_t>(stage25_lemmas.size());
                    verify_extra.push_back(lemma.universal_lemma);
                    verify_idxs.push_back(SubgoalRecord::kSyntheticIdx);
                    verify_lids.push_back(main_lid);
                    for (size_t oi = 0; oi < gp.orig_negated_assertions.size(); ++oi) {
                        verify_extra.push_back(gp.orig_negated_assertions[oi]);
                        uint32_t oidx = (oi < gp.orig_negated_indices.size())
                                            ? gp.orig_negated_indices[oi]
                                            : SubgoalRecord::kSyntheticIdx;
                        verify_idxs.push_back(oidx);
                        verify_lids.push_back(-1);
                    }
                    if (!tgt.is_var && lemma.universal_lemma->is_quantified()) {
                        Term* lbody = lemma.universal_lemma->as_quant()->subformula();
                        auto lvars = lemma.universal_lemma->as_quant()->variables();
                        if (lvars.size() == 1 + v.orig_gen_terms.size()) {
                            std::unordered_map<TermVariable*, Term*> lsubst;
                            lsubst[lvars[0]] = tgt.term;
                            for (size_t gi = 0; gi < v.orig_gen_terms.size(); ++gi) {
                                lsubst[lvars[gi + 1]] = v.orig_gen_terms[gi];
                            }
                            verify_extra.push_back(substitute_term(th, lbody, lsubst));
                            verify_idxs.push_back(SubgoalRecord::kSyntheticIdx);
                            verify_lids.push_back(main_lid);
                        }
                    }

                    if (finalize_proved_goal(gp, lemma, verify_extra, verify_idxs, verify_lids)) {
                        return true;
                    }
                }
            }
        }
        return false;
    };

    // Stage 1: Fast depth-1 sweep across ALL top targets.
    if (run_pass(cfg_.subgoal_timeout_ms, /*max_depth_limit=*/1, /*max_targets=*/5, /*max_variants=*/3)) {
        return LBool::UNSAT;
    }

    // Stage 1.25: Functional Induction directly from `define-fun-rec` and recursive quantified
    // `ite`/`match`/tester axioms (with conservative global well-foundedness verification!).
    if (cfg_.enable_functional_induction && !oracle.budget_exhausted() && oracle.parent_remaining_ms() > 200) {
        std::vector<FunctionalScheme> schemes =
            FunctionalSchemeExtractor::extract(th, rec_defs, assertions, rec_axioms);
        size_t func_tries = 0;
        for (const GoalProblem& gp : goals) {
            if (oracle.budget_exhausted() || func_tries >= 4 || !gp.conjecture_body) break;
            AxiomBundle gp_axioms = make_goal_axioms(gp, {});

            std::unordered_set<Term*, TermPtrHash, TermPtrEq> goal_prim_set;
            if (gp.from_explicit_quant) {
                for (TermVariable* uv : gp.universal_vars) goal_prim_set.insert(uv);
            } else {
                for (Term* sk : gp.skolem_consts) goal_prim_set.insert(sk);
            }

            for (const FunctionalScheme& raw_sc : schemes) {
                if (oracle.budget_exhausted() || func_tries >= 4) break;
                std::vector<std::vector<Term*>> calls;
                collect_calls_of_fun(gp.conjecture_body, raw_sc.fn, calls);
                if (calls.empty()) continue;

                const size_t k = raw_sc.params.size();
                // Precompute invariant parameter positions of `raw_sc`.
                std::vector<bool> inv_pos(k, true);
                for (size_t j = 0; j < k; ++j) {
                    for (const auto& br : raw_sc.branches) {
                        if (br.param_patterns[j] != raw_sc.params[j]) { inv_pos[j] = false; break; }
                        for (const auto& rc : br.rec_calls) {
                            if (rc[j] != raw_sc.params[j]) { inv_pos[j] = false; break; }
                        }
                        if (!inv_pos[j]) break;
                    }
                }

                for (const auto& call_args : calls) {
                    if (oracle.budget_exhausted() || func_tries >= 4 || call_args.size() != k) break;

                    std::vector<size_t> active_pos;
                    std::vector<Term*> orig_ind_terms;
                    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_ind;
                    std::unordered_map<TermVariable*, Term*> inv_subst;
                    bool call_ok = true;

                    for (size_t j = 0; j < k; ++j) {
                        Term* ea = unwrap_annot(call_args[j]);
                        if (goal_prim_set.count(ea) && seen_ind.insert(ea).second) {
                            active_pos.push_back(j);
                            orig_ind_terms.push_back(ea);
                        } else if (inv_pos[j]) {
                            compute_free_vars(ea);
                            if (is_closed(ea)) {
                                inv_subst[raw_sc.params[j]] = ea;
                            } else {
                                call_ok = false;
                                break;
                            }
                        } else {
                            call_ok = false;
                            break;
                        }
                    }
                    if (!call_ok || active_pos.empty()) continue;

                    // Specialize scheme if any invariant params were substituted with ground terms.
                    FunctionalScheme eff_sc;
                    eff_sc.fn = raw_sc.fn;
                    eff_sc.source_indices = raw_sc.source_indices;
                    for (size_t pos : active_pos) eff_sc.params.push_back(raw_sc.params[pos]);
                    for (const FunctionalBranch& br : raw_sc.branches) {
                        FunctionalBranch ebr;
                        for (TermVariable* bv : br.branch_vars) {
                            if (!inv_subst.count(bv)) ebr.branch_vars.push_back(bv);
                        }
                        for (size_t pos : active_pos) {
                            ebr.param_patterns.push_back(substitute_term(th, br.param_patterns[pos], inv_subst));
                        }
                        for (Term* c : br.path_conds) {
                            ebr.path_conds.push_back(substitute_term(th, c, inv_subst));
                        }
                        for (const auto& rc : br.rec_calls) {
                            std::vector<Term*> erc;
                            erc.reserve(active_pos.size());
                            for (size_t pos : active_pos) erc.push_back(substitute_term(th, rc[pos], inv_subst));
                            ebr.rec_calls.push_back(std::move(erc));
                        }
                        eff_sc.branches.push_back(std::move(ebr));
                    }

                    // Build `body_p` over `eff_sc.params` + `gen_vars`.
                    std::vector<TermVariable*> gen_vars;
                    std::vector<Term*> orig_gen_terms;
                    Term* body_p = nullptr;
                    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> term_repl;

                    if (gp.from_explicit_quant) {
                        std::unordered_map<TermVariable*, Term*> vsub;
                        for (size_t t = 0; t < active_pos.size(); ++t) {
                            vsub[orig_ind_terms[t]->as_var()] = eff_sc.params[t];
                            term_repl[orig_ind_terms[t]] = eff_sc.params[t];
                        }
                        for (TermVariable* uv : gp.universal_vars) {
                            if (!seen_ind.count(uv)) gen_vars.push_back(uv);
                        }
                        body_p = substitute_term(th, gp.conjecture_body, vsub);
                    } else {
                        for (size_t t = 0; t < active_pos.size(); ++t) {
                            term_repl[orig_ind_terms[t]] = eff_sc.params[t];
                        }
                        if (cfg_.enable_skolem_gen) {
                            for (Term* sk : gp.skolem_consts) {
                                if (seen_ind.count(sk)) continue;
                                TermVariable* gv = th.create_fresh_term_variable("fgv", sk->sort()->real_sort());
                                gen_vars.push_back(gv);
                                orig_gen_terms.push_back(sk);
                                term_repl[sk] = gv;
                                if (gen_vars.size() >= 4) break;
                            }
                        }
                        body_p = replace_ground_terms(th, gp.conjecture_body, term_repl);
                    }

                    // Build candidate domain guard sets: {} first (unconditional), then parameter Int bounds.
                    std::vector<std::vector<Term*>> guard_sets;
                    guard_sets.push_back({});

                    std::unordered_set<TermVariable*> param_set(eff_sc.params.begin(), eff_sc.params.end());
                    std::vector<Term*> bound_guards;
                    collect_param_int_bounds_from_formula(th, body_p, param_set, bound_guards);
                    for (const auto& bh : gp.int_bounds) {
                        auto it = term_repl.find(bh.target);
                        if (it == term_repl.end() || !it->second->is_variable()) continue;
                        TermVariable* pv = it->second->as_var();
                        if (!param_set.count(pv) || !bh.bound_term) continue;
                        Term* nb = replace_ground_terms(th, bh.bound_term, term_repl);
                        compute_free_vars(nb);
                        bool ok = true;
                        for (TermVariable* fv : nb->free_vars()) {
                            if (!param_set.count(fv)) { ok = false; break; }
                        }
                        if (!ok) continue;
                        Term* g = bh.is_lower
                                      ? th.term(smtlib::GEQ, std::array<Term*, 2>{pv, nb})
                                      : th.term(smtlib::LEQ, std::array<Term*, 2>{pv, nb});
                        if (std::find(bound_guards.begin(), bound_guards.end(), g) == bound_guards.end()) {
                            bound_guards.push_back(g);
                        }
                    }
                    if (!bound_guards.empty()) guard_sets.push_back(bound_guards);

                    for (const auto& gset : guard_sets) {
                        if (oracle.budget_exhausted() || func_tries >= 4) break;
                        ++func_tries;
                        ++stats_.candidates_tried;
                        ProvedLemma flem;
                        if (!try_functional_induction(th, oracle, active, gp_axioms, eff_sc, eff_sc.params,
                                                      gen_vars, body_p, gset,
                                                      std::min<int64_t>(cfg_.subgoal_timeout_ms, 260), flem) ||
                            !flem.universal_lemma) {
                            continue;
                        }
                        const int32_t main_lid = static_cast<int32_t>(stage25_lemmas.size());
                        std::vector<Term*> verify_extra;
                        std::vector<uint32_t> verify_idxs;
                        std::vector<int32_t> verify_lids;
                        verify_extra.push_back(flem.universal_lemma);
                        verify_idxs.push_back(SubgoalRecord::kSyntheticIdx);
                        verify_lids.push_back(main_lid);
                        for (size_t oi = 0; oi < gp.orig_negated_assertions.size(); ++oi) {
                            verify_extra.push_back(gp.orig_negated_assertions[oi]);
                            uint32_t oidx = (oi < gp.orig_negated_indices.size())
                                                ? gp.orig_negated_indices[oi]
                                                : SubgoalRecord::kSyntheticIdx;
                            verify_idxs.push_back(oidx);
                            verify_lids.push_back(-1);
                        }
                        if (!gp.from_explicit_quant && flem.universal_lemma->is_quantified()) {
                            auto* q = flem.universal_lemma->as_quant();
                            if (q->variables().size() == orig_ind_terms.size() + orig_gen_terms.size()) {
                                std::unordered_map<TermVariable*, Term*> sm;
                                for (size_t t = 0; t < orig_ind_terms.size(); ++t) {
                                    sm[q->variables()[t]] = orig_ind_terms[t];
                                }
                                for (size_t g = 0; g < orig_gen_terms.size(); ++g) {
                                    sm[q->variables()[orig_ind_terms.size() + g]] = orig_gen_terms[g];
                                }
                                verify_extra.push_back(substitute_term(th, q->subformula(), sm));
                                verify_idxs.push_back(SubgoalRecord::kSyntheticIdx);
                                verify_lids.push_back(main_lid);
                            }
                        }
                        if (finalize_proved_goal(gp, flem, verify_extra, verify_idxs, verify_lids)) {
                            return LBool::UNSAT;
                        }
                    }
                }
            }
        }
    }

    // Stage 1.5: Simultaneous two-variable ADT structural induction (`size(x) + size(y)`).
    if (cfg_.enable_adt_induction && !oracle.budget_exhausted() && oracle.parent_remaining_ms() > 250) {
        for (const GoalProblem& gp : goals) {
            if (oracle.budget_exhausted() || !gp.conjecture_body) break;
            auto targets = active.rank_targets(gp, /*allow_adt=*/true, /*allow_int=*/false, /*allow_subterms=*/false);
            std::vector<InductionTarget> adt_prim;
            for (const auto& t : targets) {
                if (!t.is_subterm && t.sort && GoalExtractor::is_inductive_adt_sort(t.sort)) {
                    adt_prim.push_back(t);
                    if (adt_prim.size() >= 2) break;
                }
            }
            if (adt_prim.size() < 2) continue;
            TermVariable* v1 = nullptr;
            TermVariable* v2 = nullptr;
            std::vector<TermVariable*> gen_rest;
            std::vector<Term*> orig_terms;
            Term* pbody = gp.conjecture_body;
            if (adt_prim[0].is_var && adt_prim[1].is_var) {
                v1 = adt_prim[0].term->as_var();
                v2 = adt_prim[1].term->as_var();
                for (TermVariable* uv : gp.universal_vars) {
                    if (uv != v1 && uv != v2) gen_rest.push_back(uv);
                }
            } else if (!adt_prim[0].is_var && !adt_prim[1].is_var) {
                v1 = th.create_fresh_term_variable("sim_x", adt_prim[0].sort);
                v2 = th.create_fresh_term_variable("sim_y", adt_prim[1].sort);
                orig_terms.push_back(adt_prim[0].term);
                orig_terms.push_back(adt_prim[1].term);
                std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> repl{
                    {adt_prim[0].term, v1}, {adt_prim[1].term, v2}};
                for (Term* sk : gp.skolem_consts) {
                    if (sk == adt_prim[0].term || sk == adt_prim[1].term) continue;
                    TermVariable* gv = th.create_fresh_term_variable("sim_g", sk->sort()->real_sort());
                    gen_rest.push_back(gv);
                    orig_terms.push_back(sk);
                    repl[sk] = gv;
                    if (gen_rest.size() >= 3) break;
                }
                pbody = replace_ground_terms(th, gp.conjecture_body, repl);
            } else {
                continue;
            }
            if (!contains_term_var(pbody, v1) || !contains_term_var(pbody, v2)) continue;
            ++stats_.candidates_tried;
            AxiomBundle gp_axioms = make_goal_axioms(gp, {});
            ProvedLemma sim_lem;
            if (try_adt_simultaneous_pair(th, oracle, active, gp_axioms, v1, v2, gen_rest, pbody,
                                          std::min<int64_t>(cfg_.subgoal_timeout_ms, 220), sim_lem) &&
                sim_lem.universal_lemma) {
                const int32_t main_lid = static_cast<int32_t>(stage25_lemmas.size());
                std::vector<Term*> verify_extra;
                std::vector<uint32_t> verify_idxs;
                std::vector<int32_t> verify_lids;
                verify_extra.push_back(sim_lem.universal_lemma);
                verify_idxs.push_back(SubgoalRecord::kSyntheticIdx);
                verify_lids.push_back(main_lid);
                for (size_t oi = 0; oi < gp.orig_negated_assertions.size(); ++oi) {
                    verify_extra.push_back(gp.orig_negated_assertions[oi]);
                    verify_idxs.push_back(oi < gp.orig_negated_indices.size() ? gp.orig_negated_indices[oi]
                                                                              : SubgoalRecord::kSyntheticIdx);
                    verify_lids.push_back(-1);
                }
                if (!orig_terms.empty() && sim_lem.universal_lemma->is_quantified()) {
                    auto* q = sim_lem.universal_lemma->as_quant();
                    if (q->variables().size() == orig_terms.size()) {
                        std::unordered_map<TermVariable*, Term*> sm;
                        for (size_t i = 0; i < orig_terms.size(); ++i) sm[q->variables()[i]] = orig_terms[i];
                        verify_extra.push_back(substitute_term(th, q->subformula(), sm));
                        verify_idxs.push_back(SubgoalRecord::kSyntheticIdx);
                        verify_lids.push_back(main_lid);
                    }
                }
                if (finalize_proved_goal(gp, sim_lem, verify_extra, verify_idxs, verify_lids)) {
                    return LBool::UNSAT;
                }
            }
            break;
        }
    }

    // Stage 2: Depth-2 nested induction on the top 2 ranked targets.
    if (cfg_.max_depth >= 2 && !oracle.budget_exhausted() &&
        stats_.candidates_tried < cfg_.max_candidates) {
        if (run_pass(cfg_.subgoal_timeout_ms, cfg_.max_depth, /*max_targets=*/2, /*max_variants=*/2)) {
            return LBool::UNSAT;
        }
    }

    // Stage 2.5: QuickCheck-Filtered Rich List/Tree/Nat/Int Lemma Discovery!
    if ((cfg_.enable_adt_induction || cfg_.enable_int_induction) && !goals.empty() &&
        !oracle.budget_exhausted() && oracle.parent_remaining_ms() > 300) {
        const GoalProblem& gp0 = goals[0];
        bool quick_falsified = false;

        GroundQuickChecker qc(th, rec_defs, gp0.axioms);

        // Fast ground QuickCheck falsification guard on closed universal conjectures.
        if (cfg_.enable_quickcheck && gp0.from_explicit_quant && gp0.conjecture_body &&
            !gp0.universal_vars.empty() && qc.has_rules()) {
            ++stats_.quickcheck_tested;
            if (qc.check_universal(gp0.universal_vars, gp0.conjecture_body) == QuickCheckResult::Falsified) {
                ++stats_.quickcheck_rejected;
                quick_falsified = true;
            }
        }

        // Fallback base-case falsification guard via oracle (for under-defined axioms).
        if (!quick_falsified && gp0.conjecture_body && gp0.axioms.size() <= 32) {
            auto t0 = active.rank_targets(gp0, true, false, false);
            if (!t0.empty() && !t0[0].is_subterm && t0[0].sort &&
                GoalExtractor::is_inductive_adt_sort(t0[0].sort)) {
                Sort* T0 = t0[0].sort;
                SortSymbol* sym0 = T0->symbol();
                auto dt_args0 = T0->args();
                const auto& ctors0 = sym0->dt_constructors();
                for (size_t ci = 0; ci < ctors0.size(); ++ci) {
                    if (ctors0[ci].selector_sorts.empty()) {
                        FunctionSymbol* c0fn = th.instantiate_dt_constructor(sym0, ci, dt_args0);
                        Term* c0t = th.term(c0fn);
                        std::vector<Term*> chk;
                        if (t0[0].is_var) {
                            std::unordered_map<TermVariable*, Term*> sm{{t0[0].term->as_var(), c0t}};
                            for (TermVariable* uv : gp0.universal_vars) {
                                if (uv != t0[0].term->as_var()) sm[uv] = mk_fresh_skolem(th, "qf", uv->sort());
                            }
                            chk.push_back(util_not(th, substitute_term(th, gp0.conjecture_body, sm)));
                        } else {
                            chk = gp0.orig_negated_assertions;
                            chk.push_back(th.mk_eq(t0[0].term, c0t));
                        }
                        if (oracle.check_unsat(gp0.axioms, chk, 60, true) == LBool::SAT) {
                            quick_falsified = true;
                        }
                        break;
                    }
                }
            }
        }

        if (!quick_falsified && gp0.conjecture_body && gp0.axioms.size() <= 36) {
            std::vector<Sort*> adt_sorts;
            collect_inductive_adt_sorts_in_term(gp0.conjecture_body, adt_sorts);
            if (adt_sorts.empty()) {
                // Deep-embedded UFDT benchmarks declare ADT operations in axioms even when the
                // top-level ground goal references syntax/interpreter sorts!
                for (Term* ax : gp0.axioms) {
                    collect_inductive_adt_sorts_in_term(ax, adt_sorts);
                    if (adt_sorts.size() >= 2) break;
                }
            }

            std::unordered_set<FunctionSymbol*> all_funs;
            for (Term* ax : gp0.axioms) collect_funs_in_term(ax, all_funs);
            collect_funs_in_term(gp0.conjecture_body, all_funs);
            for (const RecFunDef& def : rec_defs) {
                if (def.fn) all_funs.insert(def.fn);
            }

            AxiomBundle aug_axioms = make_goal_axioms(gp0, {});
            size_t oracle_lemma_attempts = 0;
            constexpr size_t kMaxOracleLemmaAttempts = 20;

            auto passes_qc = [&](TermVariable* iv, std::span<TermVariable* const> gvs, Term* lbody) -> bool {
                if (!cfg_.enable_quickcheck || !qc.has_rules()) return true;
                std::vector<TermVariable*> av;
                av.reserve(1 + gvs.size());
                av.push_back(iv);
                av.insert(av.end(), gvs.begin(), gvs.end());
                ++stats_.quickcheck_tested;
                if (qc.check_universal(av, lbody) == QuickCheckResult::Falsified) {
                    ++stats_.quickcheck_rejected;
                    return false;
                }
                return true;
            };

            auto try_prove_adt_lemma = [&](TermVariable* iv,
                                           std::span<TermVariable* const> gvs,
                                           Term* lbody) -> bool {
                if (oracle.budget_exhausted() || oracle.parent_remaining_ms() <= 180 ||
                    oracle_lemma_attempts >= kMaxOracleLemmaAttempts) {
                    return false;
                }
                if (!passes_qc(iv, gvs, lbody)) return false;
                ++oracle_lemma_attempts;
                ProvedLemma lem;
                if (try_adt_structural(th, oracle, active, aug_axioms, iv, gvs, lbody,
                                       /*depth=*/1, /*max_depth_limit=*/1,
                                       std::max<int64_t>(180, cfg_.subgoal_timeout_ms * 3 / 4), lem) &&
                    lem.universal_lemma) {
                    const int32_t lid = static_cast<int32_t>(stage25_lemmas.size());
                    proved_lemmas_.push_back(lem.universal_lemma);
                    aug_axioms.push(lem.universal_lemma, SubgoalRecord::kSyntheticIdx, lid);
                    stage25_lemmas.push_back(std::move(lem));
                    return true;
                }
                return false;
            };

            auto try_prove_int_lemma = [&](TermVariable* iv, Term* lbody, int64_t lb) -> bool {
                if (!cfg_.enable_int_induction || oracle.budget_exhausted() ||
                    oracle.parent_remaining_ms() <= 180 ||
                    oracle_lemma_attempts >= kMaxOracleLemmaAttempts) {
                    return false;
                }
                Term* guard = th.term(smtlib::GEQ, std::array<Term*, 2>{iv, mk_int_const(th, lb)});
                if (!passes_qc(iv, {}, th.mk_implies(guard, lbody))) return false;
                ++oracle_lemma_attempts;
                ProvedLemma lem;
                if (try_int_upward(th, oracle, active, aug_axioms, iv, {}, lbody, mk_int_const(th, lb),
                                   /*depth=*/1, /*max_depth_limit=*/1,
                                   std::max<int64_t>(180, cfg_.subgoal_timeout_ms * 3 / 4), lem) &&
                    lem.universal_lemma) {
                    const int32_t lid = static_cast<int32_t>(stage25_lemmas.size());
                    proved_lemmas_.push_back(lem.universal_lemma);
                    aug_axioms.push(lem.universal_lemma, SubgoalRecord::kSyntheticIdx, lid);
                    stage25_lemmas.push_back(std::move(lem));
                    return true;
                }
                return false;
            };

            const size_t max_sorts = std::min<size_t>(adt_sorts.size(), 2);
            for (size_t si = 0; si < max_sorts && !oracle.budget_exhausted(); ++si) {
                Sort* T = adt_sorts[si];
                SortSymbol* sym = T->symbol();
                auto dt_args = T->args();
                const auto& ctors = sym->dt_constructors();

                FunctionSymbol* c0 = nullptr;
                FunctionSymbol* c1_unary = nullptr;
                FunctionSymbol* c_cons = nullptr;
                Sort* cons_elem_sort = nullptr;
                bool cons_elem_first = true;

                for (size_t ci = 0; ci < ctors.size(); ++ci) {
                    const auto& sels = ctors[ci].selector_sorts;
                    if (sels.empty() && !c0) {
                        c0 = th.instantiate_dt_constructor(sym, ci, dt_args);
                    } else if (sels.size() == 1 && !c1_unary) {
                        Sort* inst_s = (sym->num_params() > 0) ? sels[0]->map_sort(dt_args)->real_sort()
                                                               : sels[0]->real_sort();
                        if (inst_s->equals_sort(T)) {
                            c1_unary = th.instantiate_dt_constructor(sym, ci, dt_args);
                        }
                    } else if (sels.size() == 2 && !c_cons) {
                        Sort* s0 = (sym->num_params() > 0) ? sels[0]->map_sort(dt_args)->real_sort()
                                                           : sels[0]->real_sort();
                        Sort* s1 = (sym->num_params() > 0) ? sels[1]->map_sort(dt_args)->real_sort()
                                                           : sels[1]->real_sort();
                        if (!s0->equals_sort(T) && s1->equals_sort(T)) {
                            c_cons = th.instantiate_dt_constructor(sym, ci, dt_args);
                            cons_elem_sort = s0;
                            cons_elem_first = true;
                        } else if (s0->equals_sort(T) && !s1->equals_sort(T)) {
                            c_cons = th.instantiate_dt_constructor(sym, ci, dt_args);
                            cons_elem_sort = s1;
                            cons_elem_first = false;
                        }
                    }
                }
                if (!c0) continue;
                Term* t_c0 = th.term(c0);

                std::vector<FunctionSymbol*> bin_funs;
                std::vector<FunctionSymbol*> unary_funs;
                std::vector<FunctionSymbol*> int_measures;
                std::vector<FunctionSymbol*> adt_measures;
                std::vector<FunctionSymbol*> elem_ins_funs;
                std::vector<FunctionSymbol*> bin_preds;

                for (FunctionSymbol* fn : all_funs) {
                    if (fn->num_params() == 2 &&
                        fn->param_sorts()[0]->real_sort()->equals_sort(T) &&
                        fn->param_sorts()[1]->real_sort()->equals_sort(T)) {
                        if (fn->return_sort()->real_sort()->equals_sort(T) && active.is_recursive_fun(fn)) {
                            bin_funs.push_back(fn);
                        } else if (fn->return_sort()->real_sort()->is_bool_sort()) {
                            bin_preds.push_back(fn);
                        }
                    } else if (fn->num_params() == 1 &&
                               fn->param_sorts()[0]->real_sort()->equals_sort(T)) {
                        Sort* ret = fn->return_sort()->real_sort();
                        if (ret->equals_sort(T) && active.is_recursive_fun(fn)) {
                            unary_funs.push_back(fn);
                        } else if (ret->is_int_sort()) {
                            int_measures.push_back(fn);
                        } else if (!ret->equals_sort(T) && GoalExtractor::is_inductive_adt_sort(ret)) {
                            adt_measures.push_back(fn);
                        }
                    } else if (cons_elem_sort && fn->num_params() == 2 &&
                               fn->return_sort()->real_sort()->equals_sort(T)) {
                        Sort* p0 = fn->param_sorts()[0]->real_sort();
                        Sort* p1 = fn->param_sorts()[1]->real_sort();
                        if ((p0->equals_sort(cons_elem_sort) && p1->equals_sort(T)) ||
                            (p0->equals_sort(T) && p1->equals_sort(cons_elem_sort))) {
                            elem_ins_funs.push_back(fn);
                        }
                    }
                }

                // Order binary recursive functions by dependency (base ops like `add`/`app` before `mul`!).
                std::unordered_map<FunctionSymbol*, uint32_t> dep_score;
                for (FunctionSymbol* f : bin_funs) {
                    uint32_t deps = 0;
                    for (Term* ax : gp0.axioms) {
                        std::unordered_set<FunctionSymbol*> axf;
                        collect_funs_in_term(ax, axf);
                        if (!axf.count(f)) continue;
                        for (FunctionSymbol* other : bin_funs) {
                            if (other != f && axf.count(other)) ++deps;
                        }
                    }
                    dep_score[f] = deps;
                }
                std::sort(bin_funs.begin(), bin_funs.end(), [&](FunctionSymbol* a, FunctionSymbol* b) {
                    if (dep_score[a] != dep_score[b]) return dep_score[a] < dep_score[b];
                    return a->name() < b->name();
                });
                std::sort(unary_funs.begin(), unary_funs.end(),
                          [](FunctionSymbol* a, FunctionSymbol* b) { return a->name() < b->name(); });
                std::sort(int_measures.begin(), int_measures.end(),
                          [](FunctionSymbol* a, FunctionSymbol* b) { return a->name() < b->name(); });
                if (bin_funs.size() > 3) bin_funs.resize(3);
                if (unary_funs.size() > 3) unary_funs.resize(3);
                if (int_measures.size() > 3) int_measures.resize(3);
                if (adt_measures.size() > 2) adt_measures.resize(2);
                if (elem_ins_funs.size() > 2) elem_ins_funs.resize(2);
                if (bin_preds.size() > 2) bin_preds.resize(2);

                TermVariable* vx = th.create_fresh_term_variable("lm_x", T);
                TermVariable* vy = th.create_fresh_term_variable("lm_y", T);
                TermVariable* vz = th.create_fresh_term_variable("lm_z", T);
                std::array<TermVariable*, 1> g_y{vy};
                std::array<TermVariable*, 2> g_yz{vy, vz};

                // 1. Single-function algebraic laws (right-id/zero, right-succ, assoc, comm, idempotence)
                for (FunctionSymbol* f : bin_funs) {
                    if (oracle.budget_exhausted()) break;
                    // `∀x. f(x, c0) = x` (e.g. `app(xs, nil) = xs`, `add(x, Z) = x`) or `f(x, c0) = c0`
                    if (!try_prove_adt_lemma(vx, {}, th.mk_eq(th.term(f, std::array<Term*, 2>{vx, t_c0}), vx))) {
                        try_prove_adt_lemma(vx, {}, th.mk_eq(th.term(f, std::array<Term*, 2>{vx, t_c0}), t_c0));
                    }
                    // `∀x, y. f(x, c1(y)) = c1(f(x, y))`
                    if (c1_unary) {
                        Term* c1y = th.term(c1_unary, vy);
                        Term* lhs = th.term(f, std::array<Term*, 2>{vx, c1y});
                        Term* rhs = th.term(c1_unary, th.term(f, std::array<Term*, 2>{vx, vy}));
                        try_prove_adt_lemma(vx, g_y, th.mk_eq(lhs, rhs));
                    }
                    // `∀x, y, z. f(f(x, y), z) = f(x, f(y, z))`
                    {
                        Term* fxy = th.term(f, std::array<Term*, 2>{vx, vy});
                        Term* fyz = th.term(f, std::array<Term*, 2>{vy, vz});
                        try_prove_adt_lemma(vx, g_yz, th.mk_eq(
                            th.term(f, std::array<Term*, 2>{fxy, vz}),
                            th.term(f, std::array<Term*, 2>{vx, fyz})));
                    }
                    // `∀x, y. f(x, y) = f(y, x)`
                    try_prove_adt_lemma(vx, g_y, th.mk_eq(
                        th.term(f, std::array<Term*, 2>{vx, vy}),
                        th.term(f, std::array<Term*, 2>{vy, vx})));
                }

                // 2. Pairwise binary laws (`mul` over `add`: right-succ, distributivity, commutativity)
                for (size_t i = 0; i < bin_funs.size() && !oracle.budget_exhausted(); ++i) {
                    for (size_t j = i + 1; j < bin_funs.size() && !oracle.budget_exhausted(); ++j) {
                        FunctionSymbol* f1 = bin_funs[i];
                        FunctionSymbol* f2 = bin_funs[j];
                        if (c1_unary) {
                            Term* c1y = th.term(c1_unary, vy);
                            Term* lhs = th.term(f2, std::array<Term*, 2>{vx, c1y});
                            Term* f2xy = th.term(f2, std::array<Term*, 2>{vx, vy});
                            if (!try_prove_adt_lemma(vx, g_y, th.mk_eq(lhs, th.term(f1, std::array<Term*, 2>{vx, f2xy})))) {
                                try_prove_adt_lemma(vx, g_y, th.mk_eq(lhs, th.term(f1, std::array<Term*, 2>{f2xy, vx})));
                            }
                        }
                        {
                            Term* lhs = th.term(f2, std::array<Term*, 2>{th.term(f1, std::array<Term*, 2>{vx, vy}), vz});
                            Term* rhs = th.term(f1, std::array<Term*, 2>{
                                th.term(f2, std::array<Term*, 2>{vx, vz}),
                                th.term(f2, std::array<Term*, 2>{vy, vz})});
                            try_prove_adt_lemma(vx, g_yz, th.mk_eq(lhs, rhs));
                        }
                        try_prove_adt_lemma(vx, g_y, th.mk_eq(
                            th.term(f2, std::array<Term*, 2>{vx, vy}),
                            th.term(f2, std::array<Term*, 2>{vy, vx})));
                    }
                }

                // 3. Rich List / Tree / Nat unary-function laws (`rev`, `mirror`, `double`, `sort`)!
                for (FunctionSymbol* u : unary_funs) {
                    if (oracle.budget_exhausted()) break;
                    // Binary interaction: anti-homomorphism `rev(app(xs, ys)) = app(rev(ys), rev(xs))`
                    // & homomorphism `u(f(x, y)) = f(u(x), u(y))` & singleton append `rev(app(xs, [h])) = cons(h, rev(xs))`
                    for (FunctionSymbol* f : bin_funs) {
                        if (oracle.budget_exhausted()) break;
                        Term* uf_lhs = th.term(u, th.term(f, std::array<Term*, 2>{vx, vy}));
                        Term* anti_rhs = th.term(f, std::array<Term*, 2>{th.term(u, vy), th.term(u, vx)});
                        if (!try_prove_adt_lemma(vx, g_y, th.mk_eq(uf_lhs, anti_rhs))) {
                            Term* hom_rhs = th.term(f, std::array<Term*, 2>{th.term(u, vx), th.term(u, vy)});
                            try_prove_adt_lemma(vx, g_y, th.mk_eq(uf_lhs, hom_rhs));
                        }
                        if (c_cons && cons_elem_sort) {
                            TermVariable* vh = th.create_fresh_term_variable("lm_h", cons_elem_sort);
                            Term* sing = cons_elem_first
                                             ? th.term(c_cons, std::array<Term*, 2>{vh, t_c0})
                                             : th.term(c_cons, std::array<Term*, 2>{t_c0, vh});
                            Term* lhs = th.term(u, th.term(f, std::array<Term*, 2>{vx, sing}));
                            Term* rhs = cons_elem_first
                                            ? th.term(c_cons, std::array<Term*, 2>{vh, th.term(u, vx)})
                                            : th.term(c_cons, std::array<Term*, 2>{th.term(u, vx), vh});
                            try_prove_adt_lemma(vx, std::array<TermVariable*, 1>{vh}, th.mk_eq(lhs, rhs));
                        }
                    }
                    // Involution `u(u(x)) = x` (`rev(rev(xs)) = xs`, `mirror(mirror(t)) = t`)
                    // or idempotence `u(u(x)) = u(x)`!
                    Term* uux = th.term(u, th.term(u, vx));
                    if (!try_prove_adt_lemma(vx, {}, th.mk_eq(uux, vx))) {
                        try_prove_adt_lemma(vx, {}, th.mk_eq(uux, th.term(u, vx)));
                    }
                }

                // 4. Measure homomorphisms, preservation & UFDTLIA arithmetic bounds!
                for (FunctionSymbol* m : int_measures) {
                    if (oracle.budget_exhausted()) break;
                    // Arithmetic lower bounds: `m(x) >= 1` or `m(x) >= 0`
                    if (!try_prove_adt_lemma(vx, {}, th.term(smtlib::GEQ, std::array<Term*, 2>{
                                                         th.term(m, vx), th.numeral(1, th.int_sort())}))) {
                        try_prove_adt_lemma(vx, {}, th.term(smtlib::GEQ, std::array<Term*, 2>{
                                                        th.term(m, vx), th.numeral(0, th.int_sort())}));
                    }
                    // Homomorphism: `len(app(xs, ys)) = len(xs) + len(ys)`
                    for (FunctionSymbol* f : bin_funs) {
                        if (oracle.budget_exhausted()) break;
                        Term* lhs = th.term(m, th.term(f, std::array<Term*, 2>{vx, vy}));
                        Term* rhs = th.term(smtlib::PLUS, std::array<Term*, 2>{th.term(m, vx), th.term(m, vy)});
                        try_prove_adt_lemma(vx, g_y, th.mk_eq(lhs, rhs));
                    }
                    // Element-inserting step: `len(snoc(xs, e)) = len(xs) + 1`, `len(insort(e, xs)) = len(xs) + 1`
                    for (FunctionSymbol* ins : elem_ins_funs) {
                        if (oracle.budget_exhausted() || !cons_elem_sort) break;
                        TermVariable* ve = th.create_fresh_term_variable("lm_e", cons_elem_sort);
                        const bool e_first = ins->param_sorts()[0]->real_sort()->equals_sort(cons_elem_sort);
                        Term* ins_app = e_first
                                            ? th.term(ins, std::array<Term*, 2>{ve, vx})
                                            : th.term(ins, std::array<Term*, 2>{vx, ve});
                        Term* rhs = th.term(smtlib::PLUS, std::array<Term*, 2>{
                            th.term(m, vx), th.numeral(1, th.int_sort())});
                        try_prove_adt_lemma(vx, std::array<TermVariable*, 1>{ve},
                                            th.mk_eq(th.term(m, ins_app), rhs));
                    }
                    // Preservation: `len(rev(xs)) = len(xs)`, `len(sort(xs)) = len(xs)`, `size(mirror(t)) = size(t)`
                    for (FunctionSymbol* u : unary_funs) {
                        if (oracle.budget_exhausted()) break;
                        Term* lhs = th.term(m, th.term(u, vx));
                        Term* rhs = th.term(m, vx);
                        try_prove_adt_lemma(vx, {}, th.mk_eq(lhs, rhs));
                    }
                }

                // ADT-valued measures (`len : List -> Nat`, `size : Tree -> Nat`)!
                for (FunctionSymbol* m : adt_measures) {
                    if (oracle.budget_exhausted()) break;
                    Sort* T2 = m->return_sort()->real_sort();
                    // Find unary self-recursive successor constructor on `T2` (e.g. `S` / `succ` on `Nat`).
                    FunctionSymbol* c1_t2 = nullptr;
                    if (T2->is_datatype_sort()) {
                        SortSymbol* sym2 = T2->symbol();
                        auto dt_args2 = T2->args();
                        const auto& ctors2 = sym2->dt_constructors();
                        for (size_t ci2 = 0; ci2 < ctors2.size(); ++ci2) {
                            const auto& sels2 = ctors2[ci2].selector_sorts;
                            if (sels2.size() == 1) {
                                Sort* is2 = (sym2->num_params() > 0) ? sels2[0]->map_sort(dt_args2)->real_sort()
                                                                     : sels2[0]->real_sort();
                                if (is2->equals_sort(T2)) {
                                    c1_t2 = th.instantiate_dt_constructor(sym2, ci2, dt_args2);
                                    break;
                                }
                            }
                        }
                    }
                    // Element-inserting step BEFORE unary preservation so `len(sort(xs)) = len(xs)` uses `len(insort(e, xs)) = succ(len(xs))`!
                    if (c1_t2 && cons_elem_sort) {
                        for (FunctionSymbol* ins : elem_ins_funs) {
                            if (oracle.budget_exhausted()) break;
                            TermVariable* ve = th.create_fresh_term_variable("lm_e2", cons_elem_sort);
                            const bool e_first = ins->param_sorts()[0]->real_sort()->equals_sort(cons_elem_sort);
                            Term* ins_app = e_first
                                                ? th.term(ins, std::array<Term*, 2>{ve, vx})
                                                : th.term(ins, std::array<Term*, 2>{vx, ve});
                            Term* rhs = th.term(c1_t2, th.term(m, vx));
                            try_prove_adt_lemma(vx, std::array<TermVariable*, 1>{ve},
                                                th.mk_eq(th.term(m, ins_app), rhs));
                        }
                    }
                    for (FunctionSymbol* f : bin_funs) {
                        if (oracle.budget_exhausted()) break;
                        for (FunctionSymbol* f2 : all_funs) {
                            if (f2->num_params() == 2 &&
                                f2->param_sorts()[0]->real_sort()->equals_sort(T2) &&
                                f2->param_sorts()[1]->real_sort()->equals_sort(T2) &&
                                f2->return_sort()->real_sort()->equals_sort(T2) &&
                                active.is_recursive_fun(f2)) {
                                Term* lhs = th.term(m, th.term(f, std::array<Term*, 2>{vx, vy}));
                                Term* rhs = th.term(f2, std::array<Term*, 2>{th.term(m, vx), th.term(m, vy)});
                                try_prove_adt_lemma(vx, g_y, th.mk_eq(lhs, rhs));
                            }
                        }
                    }
                    for (FunctionSymbol* u : unary_funs) {
                        if (oracle.budget_exhausted()) break;
                        try_prove_adt_lemma(vx, {}, th.mk_eq(th.term(m, th.term(u, vx)), th.term(m, vx)));
                    }
                }

                // 5. Binary predicate laws (`leq`, `prefix`)
                for (FunctionSymbol* p : bin_preds) {
                    if (oracle.budget_exhausted()) break;
                    try_prove_adt_lemma(vy, {}, th.term(p, std::array<Term*, 2>{t_c0, vy}));
                    try_prove_adt_lemma(vx, {}, th.term(p, std::array<Term*, 2>{vx, vx}));
                    if (c1_unary) {
                        Term* pxy = th.term(p, std::array<Term*, 2>{vx, vy});
                        Term* pc1 = th.term(p, std::array<Term*, 2>{th.term(c1_unary, vx), th.term(c1_unary, vy)});
                        try_prove_adt_lemma(vy, std::array<TermVariable*, 1>{vx}, th.mk_implies(pxy, pc1));
                    }
                    for (FunctionSymbol* f : bin_funs) {
                        if (oracle.budget_exhausted()) break;
                        Term* fxy = th.term(f, std::array<Term*, 2>{vx, vy});
                        try_prove_adt_lemma(vx, g_y, th.term(p, std::array<Term*, 2>{vx, fxy}));
                    }
                }
            }

            // 6. Int-recursive function arithmetic bounds (UFLIA / UFDTLIA)
            if (cfg_.enable_int_induction && th.int_sort() && !oracle.budget_exhausted()) {
                TermVariable* vn = th.create_fresh_term_variable("lm_n", th.int_sort());
                size_t int_funs_tried = 0;
                for (FunctionSymbol* fn : all_funs) {
                    if (int_funs_tried >= 2 || oracle.budget_exhausted()) break;
                    if (fn->num_params() == 1 && fn->param_sorts()[0]->real_sort()->is_int_sort() &&
                        fn->return_sort()->real_sort()->is_int_sort() && active.is_recursive_fun(fn)) {
                        ++int_funs_tried;
                        Term* fn_n = th.term(fn, vn);
                        if (!try_prove_int_lemma(vn, th.term(smtlib::GEQ, std::array<Term*, 2>{fn_n, vn}), 0)) {
                            if (!try_prove_int_lemma(vn, th.term(smtlib::GEQ, std::array<Term*, 2>{
                                                             fn_n, th.numeral(1, th.int_sort())}), 0)) {
                                try_prove_int_lemma(vn, th.term(smtlib::GEQ, std::array<Term*, 2>{
                                                            fn_n, th.numeral(0, th.int_sort())}), 0);
                            }
                        }
                    }
                }
            }

            if (!stage25_lemmas.empty() && !oracle.budget_exhausted()) {
                // First try direct discharge of `gp0` using our newly proved sound lemmas!
                {
                    std::vector<Term*> verify_extra;
                    std::vector<uint32_t> verify_idxs;
                    std::vector<int32_t> verify_lids;
                    for (size_t li = 0; li < stage25_lemmas.size(); ++li) {
                        verify_extra.push_back(stage25_lemmas[li].universal_lemma);
                        verify_idxs.push_back(SubgoalRecord::kSyntheticIdx);
                        verify_lids.push_back(static_cast<int32_t>(li));
                    }
                    for (size_t oi = 0; oi < gp0.orig_negated_assertions.size(); ++oi) {
                        verify_extra.push_back(gp0.orig_negated_assertions[oi]);
                        verify_idxs.push_back(oi < gp0.orig_negated_indices.size()
                                                  ? gp0.orig_negated_indices[oi]
                                                  : SubgoalRecord::kSyntheticIdx);
                        verify_lids.push_back(-1);
                    }
                    ProvedLemma empty_main;
                    if (finalize_proved_goal(gp0, empty_main, verify_extra, verify_idxs, verify_lids)) {
                        return LBool::UNSAT;
                    }
                }

                // Retry proving the original goal by induction with our newly proved sound lemmas!
                const uint32_t saved_tried = stats_.candidates_tried;
                stats_.candidates_tried = 0;
                bool ok = run_pass(cfg_.subgoal_timeout_ms, /*max_depth_limit=*/1,
                                   /*max_targets=*/3, /*max_variants=*/2, stage25_lemmas);
                if (!ok && cfg_.max_depth >= 2 && !oracle.budget_exhausted()) {
                    ok = run_pass(cfg_.subgoal_timeout_ms, cfg_.max_depth,
                                  /*max_targets=*/2, /*max_variants=*/1, stage25_lemmas);
                }
                stats_.candidates_tried += saved_tried;
                if (ok) return LBool::UNSAT;
            }
        }
    }

    // Stage 3: Deep timeout pass on the #1 ranked target if ample budget remains.
    if (!oracle.budget_exhausted() &&
        cfg_.deep_subgoal_timeout_ms > cfg_.subgoal_timeout_ms &&
        oracle.parent_remaining_ms() > cfg_.deep_subgoal_timeout_ms * 2 &&
        stats_.candidates_tried < cfg_.max_candidates) {
        if (run_pass(cfg_.deep_subgoal_timeout_ms, /*max_depth_limit=*/1, /*max_targets=*/1, /*max_variants=*/2)) {
            return LBool::UNSAT;
        }
    }

    return LBool::UNKNOWN;
}

} // namespace helix::induct
