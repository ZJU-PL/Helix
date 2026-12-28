#include "induct/induct_solver.hpp"

#include "induct/induct_analyze.hpp"
#include "induct/induct_oracle.hpp"
#include "logic/function_symbol.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"

#include <algorithm>
#include <array>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace helix::induct {

namespace {

inline Term* unwrap_annot(Term* t) noexcept {
    while (t && t->is_annotated()) t = t->as_annot()->subterm();
    return t;
}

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

// Replace ONLY the `target_occ`-th syntactic occurrence (0-indexed, left-to-right) of `needle` with `repl`.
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

bool dt_directly_mentions_sort(const Sort* dt_sort, const Sort* target) {
    if (!dt_sort || !target) return false;
    const Sort* rs = dt_sort->real_sort();
    if (!rs->is_datatype_sort() || rs->equals_sort(target)) return false;
    const SortSymbol* sym = rs->symbol();
    for (const auto& c : sym->dt_constructors()) {
        for (Sort* ss : c.selector_sorts) {
            Sort* inst = (sym->num_params() > 0) ? ss->map_sort(rs->args())->real_sort() : ss->real_sort();
            if (inst->equals_sort(target)) return true;
        }
    }
    return false;
}

Term* instantiate_formula(Theory& th,
                          Term* body,
                          TermVariable* ind_var,
                          Term* ind_val,
                          std::span<TermVariable* const> gen_vars,
                          std::span<Term* const> gen_vals) {
    std::unordered_map<TermVariable*, Term*> subst;
    subst.reserve(gen_vars.size() * 2 + 4);
    subst[ind_var] = ind_val;
    for (size_t i = 0; i < gen_vars.size() && i < gen_vals.size(); ++i) {
        subst[gen_vars[i]] = gen_vals[i];
    }
    return substitute_term(th, body, subst);
}

Term* build_ih(Theory& th,
               Term* body,
               TermVariable* ind_var,
               Term* rec_val,
               std::span<TermVariable* const> gen_vars) {
    std::unordered_map<TermVariable*, Term*> subst;
    subst[ind_var] = rec_val;
    Term* inst = substitute_term(th, body, subst);
    if (gen_vars.empty()) return inst;
    return th.forall(gen_vars, inst);
}

Term* build_universal_lemma(Theory& th,
                            TermVariable* ind_var,
                            std::span<TermVariable* const> gen_vars,
                            Term* body) {
    std::vector<TermVariable*> all_vars;
    all_vars.reserve(1 + gen_vars.size());
    all_vars.push_back(ind_var);
    all_vars.insert(all_vars.end(), gen_vars.begin(), gen_vars.end());
    return th.forall(all_vars, body);
}

void collect_ground_terms_of_sort(const Term* root,
                                  const Sort* target_sort,
                                  std::vector<Term*>& out,
                                  size_t limit = 8) {
    if (!root || !target_sort || out.size() >= limit) return;
    std::unordered_set<const Term*> vis;
    std::vector<const Term*> stk{root};
    while (!stk.empty() && out.size() < limit) {
        const Term* cur = stk.back();
        stk.pop_back();
        if (!cur || !vis.insert(cur).second) continue;
        if (cur->sort() && cur->sort()->real_sort()->equals_sort(target_sort)) {
            compute_free_vars(cur);
            if (is_closed(cur) && (cur->is_application() || cur->is_constant())) {
                out.push_back(const_cast<Term*>(cur));
            }
        }
        switch (cur->kind()) {
            case TermKind::Application:
                for (Term* p : cur->as_app()->parameters()) stk.push_back(p);
                break;
            case TermKind::Annotated:
                stk.push_back(cur->as_annot()->subterm());
                break;
            case TermKind::Let:
                for (Term* v : cur->as_let()->values()) stk.push_back(v);
                stk.push_back(cur->as_let()->subterm());
                break;
            case TermKind::Match:
                stk.push_back(cur->as_match()->data_term());
                for (const auto& c : cur->as_match()->cases()) stk.push_back(c.body);
                break;
            default:
                break;
        }
    }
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

bool bound_free_of_vars(const Term* bound_term,
                        const TermVariable* ind_var,
                        std::span<TermVariable* const> gen_vars) {
    if (!bound_term) return false;
    compute_free_vars(bound_term);
    for (TermVariable* fv : bound_term->free_vars()) {
        if (fv == ind_var) return false;
        for (TermVariable* gv : gen_vars) {
            if (fv == gv) return false;
        }
    }
    return true;
}

// Pattern matcher for universal constructor-defining equations `∀vs. f(p_1..p_k) = rhs`.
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

// Extract 1-step defining rewrite rules `f(..., C(vs), ...) -> rhs` from universal axioms.
// Used ONLY to suggest candidate generalized subterm lemmas (always verified by black-box oracle!).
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
    // Walk AST without deduplicating subtrees so repeated occurrences are accurately counted!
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
                                      std::span<Term* const> axioms,
                                      std::span<Term* const> step_hyps,
                                      std::span<Term* const> extra_nested_skolems,
                                      std::span<Term* const> excluded_nested_skolems,
                                      Term* conclusion_formula,
                                      uint32_t depth,
                                      uint32_t max_depth_limit,
                                      int64_t subgoal_timeout_ms) {
    if (oracle.budget_exhausted()) return LBool::UNKNOWN;

    std::vector<Term*> extra;
    extra.reserve(step_hyps.size() + 2);
    for (Term* h : step_hyps) {
        if (h && h != th.true_term()) extra.push_back(h);
    }
    extra.push_back(util_not(th, conclusion_formula));

    LBool res = oracle.check_unsat(axioms, extra, subgoal_timeout_ms, /*emit_unfold_hints=*/true);
    if (res == LBool::UNSAT || res == LBool::SAT) {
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

    std::vector<Term*> nested_axioms(axioms.begin(), axioms.end());
    for (Term* h : step_hyps) {
        if (h && h != th.true_term()) nested_axioms.push_back(h);
    }

    if (!nested_sks.empty()) {
        ++stats_.nested_attempts;

        GoalProblem sub_prob;
        sub_prob.axioms = nested_axioms;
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
                // Also instantiate nested lemma directly at `target_sk` for instant verification!
                if (nested_lemma.universal_lemma && nested_lemma.universal_lemma->is_quantified()) {
                    auto* q = nested_lemma.universal_lemma->as_quant();
                    if (q->variables().size() == 1) {
                        std::unordered_map<TermVariable*, Term*> sm{{q->variables()[0], target_sk}};
                        verify_extra.push_back(substitute_term(th, q->subformula(), sm));
                    }
                }
                if (oracle.check_unsat(axioms, verify_extra, subgoal_timeout_ms, /*emit_unfold_hints=*/false) ==
                    LBool::UNSAT) {
                    return LBool::UNSAT;
                }
            }
        }
    }

    // Reverse-IH + 1-step Constructor-Axiom Unfolding + Common Active Subterm Generalization:
    // Automatically discovers generalized lemmas like `∀z. rev(app(z, cons(h, nil))) = cons(h, rev(z))`
    // while proving `rev(rev(xs)) = xs` — always verified via the black-box oracle!
    if (cfg_.enable_adt_induction && cfg_.enable_subterm_ind &&
        depth < max_depth_limit && !oracle.budget_exhausted() && axioms.size() <= 32) {
        Term* raw_concl = unwrap_annot(conclusion_formula);
        if (raw_concl && raw_concl->is_application() &&
            raw_concl->as_app()->function()->name() == smtlib::EQUALS &&
            raw_concl->as_app()->num_params() == 2) {
            std::vector<QuantCtorRule> rules;
            extract_quant_ctor_rules(axioms, rules);
            Term* unfolded = unfold_once_with_rules(th, raw_concl, rules);
            Term* ua = unwrap_annot(unfolded->as_app()->parameters()[0]);
            Term* ub = unwrap_annot(unfolded->as_app()->parameters()[1]);

            std::vector<Term*> gen_candidates;
            if (unfolded != raw_concl) gen_candidates.push_back(unfolded);

            // Reverse-IH rewrite: if step_hyps has a ground equality `compound_lhs = rec_sk`,
            // rewrite `rec_sk` -> `compound_lhs` on the opposite side of `unfolded`!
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
                        if (oracle.check_unsat(axioms, verify_extra, subgoal_timeout_ms,
                                               /*emit_unfold_hints=*/false) == LBool::UNSAT) {
                            return LBool::UNSAT;
                        }
                    }
                }
            }
        }
    }
    return LBool::UNKNOWN;
}

bool InductSolver::try_adt_structural(Theory& th,
                                      InductOracle& oracle,
                                      const ActivePositionAnalyzer& active,
                                      std::span<Term* const> axioms,
                                      TermVariable* ind_var,
                                      std::span<TermVariable* const> gen_vars,
                                      Term* body,
                                      uint32_t depth,
                                      uint32_t max_depth_limit,
                                      int64_t subgoal_timeout_ms,
                                      ProvedLemma& out_lemma) {
    Sort* rs = ind_var->sort()->real_sort();
    if (!GoalExtractor::is_inductive_adt_sort(rs)) return false;

    SortSymbol* sym = rs->symbol();
    auto dt_args = rs->args();
    const auto& ctors = sym->dt_constructors();

    // Order base (non-recursive) constructors before recursive ones so false conjectures fail fast!
    std::vector<size_t> ctor_order;
    ctor_order.reserve(ctors.size());
    for (size_t ci = 0; ci < ctors.size(); ++ci) {
        bool is_rec = false;
        for (Sort* ss : ctors[ci].selector_sorts) {
            Sort* inst = (sym->num_params() > 0) ? ss->map_sort(dt_args)->real_sort() : ss->real_sort();
            if (inst->equals_sort(rs)) { is_rec = true; break; }
        }
        if (!is_rec) ctor_order.push_back(ci);
    }
    for (size_t ci = 0; ci < ctors.size(); ++ci) {
        if (std::find(ctor_order.begin(), ctor_order.end(), ci) == ctor_order.end()) {
            ctor_order.push_back(ci);
        }
    }

    for (size_t ci : ctor_order) {
        if (oracle.budget_exhausted()) return false;

        const auto& ctor = ctors[ci];
        FunctionSymbol* cfn = th.instantiate_dt_constructor(sym, ci, dt_args);

        std::vector<Term*> ctor_arg_sks;
        std::vector<Term*> rec_arg_sks;
        int mutual_arg_idx = -1;
        ctor_arg_sks.reserve(ctor.selector_sorts.size());
        for (size_t si = 0; si < ctor.selector_sorts.size(); ++si) {
            Sort* ss = ctor.selector_sorts[si];
            Sort* inst_s = (sym->num_params() > 0) ? ss->map_sort(dt_args)->real_sort() : ss->real_sort();
            Term* ask = mk_fresh_skolem(th, "a", inst_s);
            ctor_arg_sks.push_back(ask);
            if (inst_s->equals_sort(rs)) {
                rec_arg_sks.push_back(ask);
            } else if (mutual_arg_idx < 0 && dt_directly_mentions_sort(inst_s, rs)) {
                mutual_arg_idx = static_cast<int>(si);
            }
        }
        Term* ctor_term = ctor_arg_sks.empty() ? static_cast<Term*>(th.term(cfn))
                                               : static_cast<Term*>(th.term(cfn, ctor_arg_sks));

        // Mutual ADT Structural Induction (e.g. Tree <-> Forest):
        // If this constructor takes an argument `b : B` of a mutually recursive ADT sort `B`
        // (whose constructors reference `A = rs`), exhaust over every constructor `D_j(d_args)` of `B`!
        // By well-founded induction on AST constructor count, EVERY `A`-arg `a_k` of `D_j` AND
        // every `C(..., b_m, ...)` for each `B`-arg `b_m` of `D_j` is STRICTLY SMALLER than
        // `C(..., D_j(d_args), ...)` — so ALL receive 100% sound structural IHs!
        if (mutual_arg_idx >= 0) {
            Sort* mut_s = ctor_arg_sks[static_cast<size_t>(mutual_arg_idx)]->sort()->real_sort();
            SortSymbol* msym = mut_s->symbol();
            auto m_args = mut_s->args();
            const auto& mctors = msym->dt_constructors();
            if (!mctors.empty() && mctors.size() <= 6) {
                bool all_mut_cases_ok = true;
                for (size_t mci = 0; mci < mctors.size(); ++mci) {
                    if (oracle.budget_exhausted()) return false;
                    FunctionSymbol* mcfn = th.instantiate_dt_constructor(msym, mci, m_args);
                    std::vector<Term*> m_arg_sks;
                    std::vector<Term*> m_ih_terms = rec_arg_sks;
                    std::vector<Term*> m_excl = rec_arg_sks;
                    m_arg_sks.reserve(mctors[mci].selector_sorts.size());
                    for (Sort* mss : mctors[mci].selector_sorts) {
                        Sort* minst = (msym->num_params() > 0) ? mss->map_sort(m_args)->real_sort() : mss->real_sort();
                        Term* msk = mk_fresh_skolem(th, "ma", minst);
                        m_arg_sks.push_back(msk);
                        if (minst->equals_sort(rs)) {
                            m_ih_terms.push_back(msk);
                            m_excl.push_back(msk);
                        } else if (minst->equals_sort(mut_s)) {
                            std::vector<Term*> smaller_args = ctor_arg_sks;
                            smaller_args[static_cast<size_t>(mutual_arg_idx)] = msk;
                            m_ih_terms.push_back(th.term(cfn, smaller_args));
                            m_excl.push_back(msk);
                        }
                    }
                    Term* m_ctor_term = m_arg_sks.empty() ? static_cast<Term*>(th.term(mcfn))
                                                          : static_cast<Term*>(th.term(mcfn, m_arg_sks));
                    std::vector<Term*> outer_args = ctor_arg_sks;
                    outer_args[static_cast<size_t>(mutual_arg_idx)] = m_ctor_term;
                    Term* full_ctor_term = th.term(cfn, outer_args);

                    std::vector<Term*> m_gen_sks;
                    m_gen_sks.reserve(gen_vars.size());
                    for (TermVariable* gv : gen_vars) m_gen_sks.push_back(mk_fresh_skolem(th, "mg", gv->sort()));
                    Term* m_concl = instantiate_formula(th, body, ind_var, full_ctor_term, gen_vars, m_gen_sks);

                    std::vector<Term*> m_hyps;
                    for (Term* ih_t : m_ih_terms) {
                        m_hyps.push_back(build_ih(th, body, ind_var, ih_t, gen_vars));
                        if (!gen_vars.empty()) {
                            m_hyps.push_back(instantiate_formula(th, body, ind_var, ih_t, gen_vars, m_gen_sks));
                        }
                    }
                    LBool mres = discharge_subgoal(th, oracle, active, axioms, m_hyps, m_gen_sks, m_excl, m_concl,
                                                   depth, max_depth_limit, subgoal_timeout_ms);
                    if (mres != LBool::UNSAT) {
                        all_mut_cases_ok = false;
                        break;
                    }
                }
                if (all_mut_cases_ok) {
                    continue; // This constructor case is completely proved via mutual ADT exhaustion!
                }
                return false;
            }
        }

        std::vector<Term*> gen_sks;
        gen_sks.reserve(gen_vars.size());
        for (TermVariable* gv : gen_vars) {
            gen_sks.push_back(mk_fresh_skolem(th, "g", gv->sort()));
        }

        Term* concl = instantiate_formula(th, body, ind_var, ctor_term, gen_vars, gen_sks);

        std::vector<Term*> step_hyps;
        step_hyps.reserve(rec_arg_sks.size() * 6);
        for (Term* r : rec_arg_sks) {
            Term* ih = build_ih(th, body, ind_var, r, gen_vars);
            step_hyps.push_back(ih);
            if (!gen_vars.empty()) {
                step_hyps.push_back(instantiate_formula(th, body, ind_var, r, gen_vars, gen_sks));
                if (gen_vars.size() == 1) {
                    std::vector<Term*> cand_gvals;
                    collect_ground_terms_of_sort(concl, gen_vars[0]->sort()->real_sort(), cand_gvals, 8);
                    for (Term* gv_term : cand_gvals) {
                        if (gv_term == gen_sks[0]) continue;
                        Term* one[1] = {gv_term};
                        step_hyps.push_back(instantiate_formula(th, body, ind_var, r, gen_vars, one));
                    }
                }
            }
        }

        // First try discharging directly (or with nested induction if needed);
        // if direct check is UNKNOWN and there are DT-sorted generalized Skolems, try a cheap
        // 1-step sound DT constructor exhaustion split on up to 3 DT `gen_sks` + synchronous IH
        // instantiation BEFORE spending budget on nested induction!
        LBool sub_res = discharge_subgoal(th, oracle, active, axioms, step_hyps, gen_sks, rec_arg_sks, concl,
                                          depth, /*max_depth_limit=*/depth, subgoal_timeout_ms);
        if (sub_res == LBool::SAT) return false;
        if (sub_res != LBool::UNSAT && !gen_sks.empty() && !oracle.budget_exhausted()) {
            std::vector<Term*> split_hyps = step_hyps;
            std::vector<Term*> desc_gen_sks = gen_sks;
            size_t split_cnt = 0;
            bool any_desc = false;
            for (size_t gi = 0; gi < gen_sks.size() && split_cnt < 3; ++gi) {
                Sort* grs = gen_sks[gi]->sort()->real_sort();
                if (!grs->is_datatype_sort()) continue;
                SortSymbol* gsym = grs->symbol();
                auto gargs = grs->args();
                const auto& gctors = gsym->dt_constructors();
                if (gctors.size() < 2 || gctors.size() > 4) continue;
                std::vector<Term*> disj;
                disj.reserve(gctors.size());
                Term* unique_rec_child = nullptr;
                size_t rec_child_count = 0;
                for (size_t gci = 0; gci < gctors.size(); ++gci) {
                    FunctionSymbol* gcfn = th.instantiate_dt_constructor(gsym, gci, gargs);
                    std::vector<Term*> c_sks;
                    c_sks.reserve(gctors[gci].selector_sorts.size());
                    for (Sort* ss : gctors[gci].selector_sorts) {
                        Sort* inst_s = (gsym->num_params() > 0) ? ss->map_sort(gargs)->real_sort() : ss->real_sort();
                        Term* cs = mk_fresh_skolem(th, "cs", inst_s);
                        c_sks.push_back(cs);
                        if (inst_s->equals_sort(grs)) {
                            unique_rec_child = cs;
                            ++rec_child_count;
                        }
                    }
                    Term* gctor_app = c_sks.empty() ? static_cast<Term*>(th.term(gcfn))
                                                    : static_cast<Term*>(th.term(gcfn, c_sks));
                    disj.push_back(th.mk_eq(gen_sks[gi], gctor_app));
                }
                split_hyps.push_back(th.mk_or(disj));
                ++split_cnt;
                if (rec_child_count == 1 && unique_rec_child) {
                    desc_gen_sks[gi] = unique_rec_child;
                    any_desc = true;
                }
            }
            if (split_cnt > 0) {
                if (any_desc && !rec_arg_sks.empty()) {
                    for (Term* r : rec_arg_sks) {
                        split_hyps.push_back(instantiate_formula(th, body, ind_var, r, gen_vars, desc_gen_sks));
                        if (gen_sks.size() <= 3) {
                            for (size_t gi = 0; gi < gen_sks.size(); ++gi) {
                                if (desc_gen_sks[gi] == gen_sks[gi]) continue;
                                std::vector<Term*> single_desc = gen_sks;
                                single_desc[gi] = desc_gen_sks[gi];
                                split_hyps.push_back(
                                    instantiate_formula(th, body, ind_var, r, gen_vars, single_desc));
                            }
                        }
                    }
                }
                sub_res = discharge_subgoal(th, oracle, active, axioms, split_hyps, gen_sks, rec_arg_sks, concl,
                                            depth, /*max_depth_limit=*/depth, subgoal_timeout_ms);
                if (sub_res == LBool::SAT) return false;
            }
        }
        if (sub_res != LBool::UNSAT) {
            if (depth < max_depth_limit && !oracle.budget_exhausted()) {
                sub_res = discharge_subgoal(th, oracle, active, axioms, step_hyps, gen_sks, rec_arg_sks, concl,
                                            depth, max_depth_limit, subgoal_timeout_ms);
            }
            if (sub_res != LBool::UNSAT) {
                return false;
            }
        }
    }

    out_lemma.universal_lemma = build_universal_lemma(th, ind_var, gen_vars, body);
    return true;
}

// Simultaneous two-variable structural induction over `(var1 : S1, var2 : S2)` using
// well-founded induction on `size(var1) + size(var2)` (proves synchronous recursive
// properties like `zip`, `leq(x, y)`, `eq_list(xs, ys)` in a single pass!).
bool InductSolver::try_adt_simultaneous_pair(Theory& th,
                                             InductOracle& oracle,
                                             const ActivePositionAnalyzer& active,
                                             std::span<Term* const> axioms,
                                             TermVariable* var1,
                                             TermVariable* var2,
                                             std::span<TermVariable* const> gen_vars,
                                             Term* body,
                                             int64_t subgoal_timeout_ms,
                                             ProvedLemma& out_lemma) {
    if (!var1 || !var2 || var1 == var2 || oracle.budget_exhausted()) return false;
    Sort* s1 = var1->sort()->real_sort();
    Sort* s2 = var2->sort()->real_sort();
    if (!GoalExtractor::is_inductive_adt_sort(s1) || !GoalExtractor::is_inductive_adt_sort(s2)) {
        return false;
    }
    SortSymbol* sym1 = s1->symbol();
    SortSymbol* sym2 = s2->symbol();
    const auto& ctors1 = sym1->dt_constructors();
    const auto& ctors2 = sym2->dt_constructors();
    if (ctors1.size() < 2 || ctors1.size() > 3 || ctors2.size() < 2 || ctors2.size() > 3) {
        return false;
    }

    auto inst_pair = [&](Term* v1_val, Term* v2_val, std::span<Term* const> gvals) -> Term* {
        std::unordered_map<TermVariable*, Term*> sm;
        sm.reserve(gen_vars.size() * 2 + 4);
        sm[var1] = v1_val;
        sm[var2] = v2_val;
        for (size_t i = 0; i < gen_vars.size() && i < gvals.size(); ++i) sm[gen_vars[i]] = gvals[i];
        return substitute_term(th, body, sm);
    };
    auto build_pair_ih = [&](Term* v1_val, Term* v2_val) -> Term* {
        std::unordered_map<TermVariable*, Term*> sm{{var1, v1_val}, {var2, v2_val}};
        Term* inst = substitute_term(th, body, sm);
        return gen_vars.empty() ? inst : static_cast<Term*>(th.forall(gen_vars, inst));
    };

    for (size_t c1 = 0; c1 < ctors1.size(); ++c1) {
        for (size_t c2 = 0; c2 < ctors2.size(); ++c2) {
            if (oracle.budget_exhausted()) return false;
            FunctionSymbol* f1 = th.instantiate_dt_constructor(sym1, c1, s1->args());
            FunctionSymbol* f2 = th.instantiate_dt_constructor(sym2, c2, s2->args());

            std::vector<Term*> args1, rec1;
            for (Sort* ss : ctors1[c1].selector_sorts) {
                Sort* is = (sym1->num_params() > 0) ? ss->map_sort(s1->args())->real_sort() : ss->real_sort();
                Term* sk = mk_fresh_skolem(th, "p1", is);
                args1.push_back(sk);
                if (is->equals_sort(s1)) rec1.push_back(sk);
            }
            std::vector<Term*> args2, rec2;
            for (Sort* ss : ctors2[c2].selector_sorts) {
                Sort* is = (sym2->num_params() > 0) ? ss->map_sort(s2->args())->real_sort() : ss->real_sort();
                Term* sk = mk_fresh_skolem(th, "p2", is);
                args2.push_back(sk);
                if (is->equals_sort(s2)) rec2.push_back(sk);
            }
            Term* t1 = args1.empty() ? static_cast<Term*>(th.term(f1)) : static_cast<Term*>(th.term(f1, args1));
            Term* t2 = args2.empty() ? static_cast<Term*>(th.term(f2)) : static_cast<Term*>(th.term(f2, args2));

            std::vector<Term*> gsks;
            gsks.reserve(gen_vars.size());
            for (TermVariable* gv : gen_vars) gsks.push_back(mk_fresh_skolem(th, "pg", gv->sort()));

            Term* concl = inst_pair(t1, t2, gsks);
            std::vector<Term*> hyps;
            // All three families have strictly smaller `size(v1) + size(v2)` -> 100% sound well-founded IHs!
            for (Term* r1 : rec1) {
                for (Term* r2 : rec2) {
                    hyps.push_back(build_pair_ih(r1, r2));
                    if (!gen_vars.empty()) hyps.push_back(inst_pair(r1, r2, gsks));
                }
                hyps.push_back(build_pair_ih(r1, t2));
                if (!gen_vars.empty()) hyps.push_back(inst_pair(r1, t2, gsks));
            }
            for (Term* r2 : rec2) {
                hyps.push_back(build_pair_ih(t1, r2));
                if (!gen_vars.empty()) hyps.push_back(inst_pair(t1, r2, gsks));
            }

            std::vector<Term*> excl;
            excl.insert(excl.end(), rec1.begin(), rec1.end());
            excl.insert(excl.end(), rec2.begin(), rec2.end());
            LBool r = discharge_subgoal(th, oracle, active, axioms, hyps, gsks, excl, concl,
                                        /*depth=*/1, /*max_depth_limit=*/1, subgoal_timeout_ms);
            if (r != LBool::UNSAT) return false;
        }
    }

    std::vector<TermVariable*> all_vars;
    all_vars.reserve(2 + gen_vars.size());
    all_vars.push_back(var1);
    all_vars.push_back(var2);
    all_vars.insert(all_vars.end(), gen_vars.begin(), gen_vars.end());
    out_lemma.universal_lemma = th.forall(all_vars, body);
    return true;
}

bool InductSolver::try_int_upward(Theory& th,
                                  InductOracle& oracle,
                                  const ActivePositionAnalyzer& active,
                                  std::span<Term* const> axioms,
                                  TermVariable* ind_var,
                                  std::span<TermVariable* const> gen_vars,
                                  Term* body,
                                  Term* base_term,
                                  uint32_t depth,
                                  uint32_t max_depth_limit,
                                  int64_t subgoal_timeout_ms,
                                  ProvedLemma& out_lemma) {
    if (oracle.budget_exhausted() || !bound_free_of_vars(base_term, ind_var, gen_vars)) return false;

    // 1. Base case: `∀gen_vars. body[ind_var := base_term]`
    {
        std::vector<Term*> gen_sks;
        gen_sks.reserve(gen_vars.size());
        for (TermVariable* gv : gen_vars) gen_sks.push_back(mk_fresh_skolem(th, "gb", gv->sort()));
        Term* base_concl = instantiate_formula(th, body, ind_var, base_term, gen_vars, gen_sks);
        if (discharge_subgoal(th, oracle, active, axioms, {}, gen_sks, {}, base_concl,
                              depth, max_depth_limit, subgoal_timeout_ms) != LBool::UNSAT) {
            return false;
        }
    }

    // 2. Step case: `(k >= base_term) ∧ IH(k) => body[ind_var := k + 1]`
    {
        Term* k_sk = mk_fresh_skolem(th, "k", th.int_sort());
        Term* k_next = mk_fresh_skolem(th, "kn", th.int_sort());
        Term* one = th.numeral(1, th.int_sort());
        Term* k_plus_1 = th.term(smtlib::PLUS, std::array<Term*, 2>{k_sk, one});
        Term* kn_minus_1 = th.term(smtlib::MINUS, std::array<Term*, 2>{k_next, one});
        Term* k_ge_b = th.term(smtlib::GEQ, std::array<Term*, 2>{k_sk, base_term});

        std::vector<Term*> gen_sks;
        gen_sks.reserve(gen_vars.size());
        for (TermVariable* gv : gen_vars) gen_sks.push_back(mk_fresh_skolem(th, "gs", gv->sort()));

        Term* step_concl = instantiate_formula(th, body, ind_var, k_plus_1, gen_vars, gen_sks);
        std::vector<Term*> step_hyps;
        step_hyps.push_back(k_ge_b);
        step_hyps.push_back(th.mk_eq(k_next, k_plus_1));
        step_hyps.push_back(th.mk_eq(k_sk, kn_minus_1));
        step_hyps.push_back(build_ih(th, body, ind_var, k_sk, gen_vars));
        if (!gen_vars.empty()) {
            step_hyps.push_back(instantiate_formula(th, body, ind_var, k_sk, gen_vars, gen_sks));
        }

        std::array<Term*, 2> excl_k{k_sk, k_next};
        LBool step_res = discharge_subgoal(th, oracle, active, axioms, step_hyps, gen_sks, excl_k, step_concl,
                                           depth, max_depth_limit, subgoal_timeout_ms);
        if (step_res == LBool::SAT) return false;

        if (step_res != LBool::UNSAT && !oracle.budget_exhausted()) {
            ++stats_.strong_int_attempts;
            TermVariable* jv = th.create_fresh_term_variable("ind_j", th.int_sort());
            Term* j_ge_b = th.term(smtlib::GEQ, std::array<Term*, 2>{jv, base_term});
            Term* j_le_k = th.term(smtlib::LEQ, std::array<Term*, 2>{jv, k_sk});
            Term* j_ih_body = build_ih(th, body, ind_var, jv, gen_vars);
            Term* strong_ih = th.forall(std::array<TermVariable*, 1>{jv},
                                        th.mk_implies(th.mk_and(j_ge_b, j_le_k), j_ih_body));
            step_hyps.push_back(strong_ih);
            Term* k_minus_1 = th.term(smtlib::MINUS, std::array<Term*, 2>{k_sk, one});
            Term* k_gt_b = th.term(smtlib::GT, std::array<Term*, 2>{k_sk, base_term});
            step_hyps.push_back(th.mk_implies(
                k_gt_b, instantiate_formula(th, body, ind_var, k_minus_1, gen_vars, gen_sks)));
            if (discharge_subgoal(th, oracle, active, axioms, step_hyps, gen_sks, excl_k, step_concl,
                                  depth, max_depth_limit, subgoal_timeout_ms) != LBool::UNSAT) {
                // Standard & strong step-1 failed while base P(b) succeeded -> try Step-2 induction
                // (`P(b) ∧ P(b+1)` and `(k >= b ∧ P(k) ∧ P(k+1)) => P(k+2)`, handles Fibonacci & parity!).
                return try_int_upward_step2(th, oracle, active, axioms, ind_var, gen_vars, body,
                                            base_term, depth, max_depth_limit, subgoal_timeout_ms, out_lemma);
            }
        }
    }

    Term* guard = th.term(smtlib::GEQ, std::array<Term*, 2>{ind_var, base_term});
    Term* guarded_body = th.mk_implies(guard, body);
    out_lemma.universal_lemma = build_universal_lemma(th, ind_var, gen_vars, guarded_body);
    return true;
}

bool InductSolver::try_int_upward_step2(Theory& th,
                                        InductOracle& oracle,
                                        const ActivePositionAnalyzer& active,
                                        std::span<Term* const> axioms,
                                        TermVariable* ind_var,
                                        std::span<TermVariable* const> gen_vars,
                                        Term* body,
                                        Term* base_term,
                                        uint32_t depth,
                                        uint32_t max_depth_limit,
                                        int64_t subgoal_timeout_ms,
                                        ProvedLemma& out_lemma) {
    if (oracle.budget_exhausted() || !bound_free_of_vars(base_term, ind_var, gen_vars)) return false;
    ++stats_.strong_int_attempts;

    Term* one = th.numeral(1, th.int_sort());
    Term* two = th.numeral(2, th.int_sort());
    Term* base_plus_1 = th.term(smtlib::PLUS, std::array<Term*, 2>{base_term, one});

    // Base 1: `∀gen_vars. body[ind_var := base_term + 1]` (Base 0 `P(base_term)` already proved!)
    {
        std::vector<Term*> gen_sks;
        gen_sks.reserve(gen_vars.size());
        for (TermVariable* gv : gen_vars) gen_sks.push_back(mk_fresh_skolem(th, "gb1", gv->sort()));
        Term* base1_concl = instantiate_formula(th, body, ind_var, base_plus_1, gen_vars, gen_sks);
        if (discharge_subgoal(th, oracle, active, axioms, {}, gen_sks, {}, base1_concl,
                              depth, max_depth_limit, subgoal_timeout_ms) != LBool::UNSAT) {
            return false;
        }
    }

    // Step-2: `(k >= base_term) ∧ IH(k) ∧ IH(k + 1) ∧ (∀j ∈ [b, k+1]. P(j)) => body[ind_var := k + 2]`
    {
        Term* k_sk = mk_fresh_skolem(th, "k2", th.int_sort());
        Term* k1_sk = mk_fresh_skolem(th, "k2a", th.int_sort());
        Term* k2_sk = mk_fresh_skolem(th, "k2b", th.int_sort());
        Term* k_plus_1 = th.term(smtlib::PLUS, std::array<Term*, 2>{k_sk, one});
        Term* k_plus_2 = th.term(smtlib::PLUS, std::array<Term*, 2>{k_sk, two});
        Term* k2_minus_1 = th.term(smtlib::MINUS, std::array<Term*, 2>{k2_sk, one});
        Term* k2_minus_2 = th.term(smtlib::MINUS, std::array<Term*, 2>{k2_sk, two});
        Term* k_ge_b = th.term(smtlib::GEQ, std::array<Term*, 2>{k_sk, base_term});

        std::vector<Term*> gen_sks;
        gen_sks.reserve(gen_vars.size());
        for (TermVariable* gv : gen_vars) gen_sks.push_back(mk_fresh_skolem(th, "gs2", gv->sort()));

        Term* step_concl = instantiate_formula(th, body, ind_var, k2_sk, gen_vars, gen_sks);
        std::vector<Term*> step_hyps;
        step_hyps.push_back(k_ge_b);
        step_hyps.push_back(th.mk_eq(k1_sk, k_plus_1));
        step_hyps.push_back(th.mk_eq(k2_sk, k_plus_2));
        step_hyps.push_back(th.mk_eq(k1_sk, k2_minus_1));
        step_hyps.push_back(th.mk_eq(k_sk, k2_minus_2));
        step_hyps.push_back(build_ih(th, body, ind_var, k_sk, gen_vars));
        step_hyps.push_back(build_ih(th, body, ind_var, k1_sk, gen_vars));
        if (!gen_vars.empty()) {
            step_hyps.push_back(instantiate_formula(th, body, ind_var, k_sk, gen_vars, gen_sks));
            step_hyps.push_back(instantiate_formula(th, body, ind_var, k1_sk, gen_vars, gen_sks));
        }
        TermVariable* jv = th.create_fresh_term_variable("ind_j2", th.int_sort());
        Term* j_ge_b = th.term(smtlib::GEQ, std::array<Term*, 2>{jv, base_term});
        Term* j_le_k1 = th.term(smtlib::LEQ, std::array<Term*, 2>{jv, k1_sk});
        Term* strong_ih = th.forall(std::array<TermVariable*, 1>{jv},
                                    th.mk_implies(th.mk_and(j_ge_b, j_le_k1),
                                                  build_ih(th, body, ind_var, jv, gen_vars)));
        step_hyps.push_back(strong_ih);

        std::array<Term*, 3> excl_k{k_sk, k1_sk, k2_sk};
        if (discharge_subgoal(th, oracle, active, axioms, step_hyps, gen_sks, excl_k, step_concl,
                              depth, max_depth_limit, subgoal_timeout_ms) != LBool::UNSAT) {
            return false;
        }
    }

    Term* guard = th.term(smtlib::GEQ, std::array<Term*, 2>{ind_var, base_term});
    Term* guarded_body = th.mk_implies(guard, body);
    out_lemma.universal_lemma = build_universal_lemma(th, ind_var, gen_vars, guarded_body);
    return true;
}

bool InductSolver::try_int_downward(Theory& th,
                                    InductOracle& oracle,
                                    const ActivePositionAnalyzer& active,
                                    std::span<Term* const> axioms,
                                    TermVariable* ind_var,
                                    std::span<TermVariable* const> gen_vars,
                                    Term* body,
                                    Term* base_term,
                                    uint32_t depth,
                                    uint32_t max_depth_limit,
                                    int64_t subgoal_timeout_ms,
                                    ProvedLemma& out_lemma) {
    if (oracle.budget_exhausted() || !bound_free_of_vars(base_term, ind_var, gen_vars)) return false;

    {
        std::vector<Term*> gen_sks;
        gen_sks.reserve(gen_vars.size());
        for (TermVariable* gv : gen_vars) gen_sks.push_back(mk_fresh_skolem(th, "gb", gv->sort()));
        Term* base_concl = instantiate_formula(th, body, ind_var, base_term, gen_vars, gen_sks);
        if (discharge_subgoal(th, oracle, active, axioms, {}, gen_sks, {}, base_concl,
                              depth, max_depth_limit, subgoal_timeout_ms) != LBool::UNSAT) {
            return false;
        }
    }

    {
        Term* k_sk = mk_fresh_skolem(th, "k", th.int_sort());
        Term* k_prev = mk_fresh_skolem(th, "kp", th.int_sort());
        Term* one = th.numeral(1, th.int_sort());
        Term* k_minus_1 = th.term(smtlib::MINUS, std::array<Term*, 2>{k_sk, one});
        Term* kp_plus_1 = th.term(smtlib::PLUS, std::array<Term*, 2>{k_prev, one});
        Term* k_le_b = th.term(smtlib::LEQ, std::array<Term*, 2>{k_sk, base_term});

        std::vector<Term*> gen_sks;
        gen_sks.reserve(gen_vars.size());
        for (TermVariable* gv : gen_vars) gen_sks.push_back(mk_fresh_skolem(th, "gs", gv->sort()));

        Term* step_concl = instantiate_formula(th, body, ind_var, k_minus_1, gen_vars, gen_sks);
        std::vector<Term*> step_hyps;
        step_hyps.push_back(k_le_b);
        step_hyps.push_back(th.mk_eq(k_prev, k_minus_1));
        step_hyps.push_back(th.mk_eq(k_sk, kp_plus_1));
        step_hyps.push_back(build_ih(th, body, ind_var, k_sk, gen_vars));
        if (!gen_vars.empty()) {
            step_hyps.push_back(instantiate_formula(th, body, ind_var, k_sk, gen_vars, gen_sks));
        }

        std::array<Term*, 2> excl_k{k_sk, k_prev};
        LBool step_res = discharge_subgoal(th, oracle, active, axioms, step_hyps, gen_sks, excl_k, step_concl,
                                           depth, max_depth_limit, subgoal_timeout_ms);
        if (step_res == LBool::SAT) return false;

        if (step_res != LBool::UNSAT && !oracle.budget_exhausted()) {
            ++stats_.strong_int_attempts;
            TermVariable* jv = th.create_fresh_term_variable("ind_j", th.int_sort());
            Term* j_ge_k = th.term(smtlib::GEQ, std::array<Term*, 2>{jv, k_sk});
            Term* j_le_b = th.term(smtlib::LEQ, std::array<Term*, 2>{jv, base_term});
            Term* j_ih_body = build_ih(th, body, ind_var, jv, gen_vars);
            Term* strong_ih = th.forall(std::array<TermVariable*, 1>{jv},
                                        th.mk_implies(th.mk_and(j_ge_k, j_le_b), j_ih_body));
            step_hyps.push_back(strong_ih);
            if (discharge_subgoal(th, oracle, active, axioms, step_hyps, gen_sks, excl_k, step_concl,
                                  depth, max_depth_limit, subgoal_timeout_ms) != LBool::UNSAT) {
                return false;
            }
        }
    }

    Term* guard = th.term(smtlib::LEQ, std::array<Term*, 2>{ind_var, base_term});
    Term* guarded_body = th.mk_implies(guard, body);
    out_lemma.universal_lemma = build_universal_lemma(th, ind_var, gen_vars, guarded_body);
    return true;
}

bool InductSolver::try_int_bidirectional(Theory& th,
                                         InductOracle& oracle,
                                         const ActivePositionAnalyzer& active,
                                         std::span<Term* const> axioms,
                                         TermVariable* ind_var,
                                         std::span<TermVariable* const> gen_vars,
                                         Term* body,
                                         uint32_t depth,
                                         uint32_t max_depth_limit,
                                         int64_t subgoal_timeout_ms,
                                         ProvedLemma& out_lemma) {
    Term* zero = th.numeral(0, th.int_sort());
    ProvedLemma up_lemma;
    if (!try_int_upward(th, oracle, active, axioms, ind_var, gen_vars, body, zero,
                        depth, max_depth_limit, subgoal_timeout_ms, up_lemma)) {
        return false;
    }
    ProvedLemma down_lemma;
    if (try_int_downward(th, oracle, active, axioms, ind_var, gen_vars, body, zero,
                         depth, max_depth_limit, subgoal_timeout_ms, down_lemma)) {
        out_lemma.universal_lemma = build_universal_lemma(th, ind_var, gen_vars, body);
        return true;
    }
    out_lemma = up_lemma;
    return true;
}

bool InductSolver::prove_by_induction(Theory& th,
                                      InductOracle& oracle,
                                      const ActivePositionAnalyzer& active,
                                      std::span<Term* const> axioms,
                                      TermVariable* ind_var,
                                      std::span<TermVariable* const> gen_vars,
                                      Term* body,
                                      const std::vector<IntBoundHint>& int_bounds,
                                      uint32_t depth,
                                      uint32_t max_depth_limit,
                                      int64_t subgoal_timeout_ms,
                                      ProvedLemma& out_lemma) {
    if (!ind_var || !body || oracle.budget_exhausted()) return false;

    Sort* rs = ind_var->sort()->real_sort();
    if (cfg_.enable_adt_induction && GoalExtractor::is_inductive_adt_sort(rs)) {
        return try_adt_structural(th, oracle, active, axioms, ind_var, gen_vars, body,
                                  depth, max_depth_limit, subgoal_timeout_ms, out_lemma);
    }

    if (cfg_.enable_int_induction && rs->is_int_sort()) {
        std::vector<Term*> lower_bounds;
        std::vector<Term*> upper_bounds;
        std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_lb, seen_ub;
        for (const auto& bh : int_bounds) {
            if (bh.target == ind_var && bh.bound_term &&
                bound_free_of_vars(bh.bound_term, ind_var, gen_vars)) {
                if (bh.is_lower) {
                    if (seen_lb.insert(bh.bound_term).second) lower_bounds.push_back(bh.bound_term);
                } else {
                    if (seen_ub.insert(bh.bound_term).second) upper_bounds.push_back(bh.bound_term);
                }
            }
        }
        auto cmp_bound = [](const Term* a, const Term* b) {
            return a->is_constant() > b->is_constant();
        };
        std::stable_sort(lower_bounds.begin(), lower_bounds.end(), cmp_bound);
        std::stable_sort(upper_bounds.begin(), upper_bounds.end(), cmp_bound);

        for (Term* lb : lower_bounds) {
            if (try_int_upward(th, oracle, active, axioms, ind_var, gen_vars, body, lb,
                               depth, max_depth_limit, subgoal_timeout_ms, out_lemma)) {
                return true;
            }
        }
        for (Term* ub : upper_bounds) {
            if (try_int_downward(th, oracle, active, axioms, ind_var, gen_vars, body, ub,
                                 depth, max_depth_limit, subgoal_timeout_ms, out_lemma)) {
                return true;
            }
        }
        if (lower_bounds.empty() && upper_bounds.empty()) {
            if (try_int_bidirectional(th, oracle, active, axioms, ind_var, gen_vars, body,
                                      depth, max_depth_limit, subgoal_timeout_ms, out_lemma)) {
                return true;
            }
        }
    }

    return false;
}

LBool InductSolver::solve(HelixSolver& parent_solver,
                          std::span<Term* const> assertions,
                          std::span<const RecFunDef> rec_defs,
                          std::span<Term* const> rec_axioms,
                          TimeoutHandler* timeout) {
    stats_ = InductStats{};
    if (assertions.empty()) return LBool::UNKNOWN;

    Theory& th = parent_solver.theory();

    std::vector<GoalProblem> goals = GoalExtractor::extract(th, assertions, rec_axioms);
    if (goals.empty()) return LBool::UNKNOWN;

    InductOracle oracle(parent_solver, rec_defs, timeout, cfg_, stats_);

    ActivePositionAnalyzer active;
    active.analyze(rec_defs, assertions);

    auto run_pass = [&](int64_t subgoal_ms, uint32_t max_depth_limit,
                        size_t max_targets_per_goal, size_t max_variants_per_target,
                        std::span<Term* const> extra_lemmas = {}) -> bool {
        for (const GoalProblem& gp : goals) {
            if (oracle.budget_exhausted() || stats_.candidates_tried >= cfg_.max_candidates) break;
            if (!gp.conjecture_body) continue;

            std::vector<Term*> eff_axioms = gp.axioms;
            eff_axioms.insert(eff_axioms.end(), extra_lemmas.begin(), extra_lemmas.end());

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
                    // Partial-occurrence subset generalization for repeated compound subterms (Vampire style):
                    // when a compound subterm occurs 2-3 times, also try generalizing a single occurrence!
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

                    ++stats_.soundness_checks;
                    std::vector<Term*> verify_extra;
                    verify_extra.reserve(2 + extra_lemmas.size() + gp.orig_negated_assertions.size());
                    for (Term* pl : extra_lemmas) verify_extra.push_back(pl);
                    verify_extra.push_back(lemma.universal_lemma);
                    for (Term* orig : gp.orig_negated_assertions) {
                        verify_extra.push_back(orig);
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
                        }
                    }

                    if (oracle.check_unsat(gp.axioms, verify_extra,
                                           std::max<int64_t>(subgoal_ms, 500),
                                           /*emit_unfold_hints=*/false) == LBool::UNSAT) {
                        stats_.proved = true;
                        return true;
                    }
                }
            }
        }
        return false;
    };

    // Stage 1: Fast depth-1 sweep across ALL top targets (prevents doomed nested induction on
    // target #1 from starving single-variable induction on target #2/#3!).
    if (run_pass(cfg_.subgoal_timeout_ms, /*max_depth_limit=*/1, /*max_targets=*/5, /*max_variants=*/3)) {
        return LBool::UNSAT;
    }

    // Stage 1.5: Simultaneous two-variable ADT structural induction (`size(x) + size(y)`)
    // for synchronous multi-parameter recursive functions (`zip`, `leq`, `eq_list`, etc.).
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
            ProvedLemma sim_lem;
            if (try_adt_simultaneous_pair(th, oracle, active, gp.axioms, v1, v2, gen_rest, pbody,
                                          std::min<int64_t>(cfg_.subgoal_timeout_ms, 220), sim_lem) &&
                sim_lem.universal_lemma) {
                ++stats_.soundness_checks;
                std::vector<Term*> verify_extra;
                verify_extra.push_back(sim_lem.universal_lemma);
                for (Term* orig : gp.orig_negated_assertions) verify_extra.push_back(orig);
                if (!orig_terms.empty() && sim_lem.universal_lemma->is_quantified()) {
                    auto* q = sim_lem.universal_lemma->as_quant();
                    if (q->variables().size() == orig_terms.size()) {
                        std::unordered_map<TermVariable*, Term*> sm;
                        for (size_t i = 0; i < orig_terms.size(); ++i) sm[q->variables()[i]] = orig_terms[i];
                        verify_extra.push_back(substitute_term(th, q->subformula(), sm));
                    }
                }
                if (oracle.check_unsat(gp.axioms, verify_extra, 500, false) == LBool::UNSAT) {
                    stats_.proved = true;
                    return LBool::UNSAT;
                }
            }
            break; // At most 1 pair attempt per solve call to stay fast
        }
    }

    // Stage 2: Depth-2 nested induction on the top 2 ranked targets.
    if (cfg_.max_depth >= 2 && !oracle.budget_exhausted() &&
        stats_.candidates_tried < cfg_.max_candidates) {
        if (run_pass(cfg_.subgoal_timeout_ms, cfg_.max_depth, /*max_targets=*/2, /*max_variants=*/2)) {
            return LBool::UNSAT;
        }
    }

    // Stage 2.5: Bounded Sound Equational/Relational Lemma Discovery on small inductive ADT goals.
    // Skip if a concrete counterexample was already observed or if time is low.
    if (cfg_.enable_adt_induction && !goals.empty() && !oracle.budget_exhausted() &&
        oracle.parent_remaining_ms() > 350) {
        const GoalProblem& gp0 = goals[0];
        // Quick base-case falsification guard: if `gp0` has a trivial base counterexample, skip Stage 2.5!
        bool quick_falsified = false;
        if (gp0.conjecture_body && gp0.axioms.size() <= 28) {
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
        if (!quick_falsified && gp0.conjecture_body && gp0.axioms.size() <= 28) {
            std::vector<Sort*> adt_sorts;
            collect_inductive_adt_sorts_in_term(gp0.conjecture_body, adt_sorts);
            std::unordered_set<FunctionSymbol*> all_funs;
            for (Term* ax : gp0.axioms) collect_funs_in_term(ax, all_funs);
            collect_funs_in_term(gp0.conjecture_body, all_funs);

            std::vector<Term*> aug_axioms = gp0.axioms;
            std::vector<Term*> proved_lemmas;

            auto try_prove_lemma = [&](TermVariable* iv,
                                       std::span<TermVariable* const> gvs,
                                       Term* lbody) -> bool {
                if (oracle.budget_exhausted() || oracle.parent_remaining_ms() <= 200) return false;
                ProvedLemma lem;
                if (try_adt_structural(th, oracle, active, aug_axioms, iv, gvs, lbody,
                                       /*depth=*/1, /*max_depth_limit=*/1, /*subgoal_timeout_ms=*/180, lem) &&
                    lem.universal_lemma) {
                    aug_axioms.push_back(lem.universal_lemma);
                    proved_lemmas.push_back(lem.universal_lemma);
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
                for (size_t ci = 0; ci < ctors.size(); ++ci) {
                    if (ctors[ci].selector_sorts.empty() && !c0) {
                        c0 = th.instantiate_dt_constructor(sym, ci, dt_args);
                    } else if (ctors[ci].selector_sorts.size() == 1 && !c1_unary) {
                        Sort* ss = ctors[ci].selector_sorts[0];
                        Sort* inst_s = (sym->num_params() > 0) ? ss->map_sort(dt_args)->real_sort() : ss->real_sort();
                        if (inst_s->equals_sort(T)) {
                            c1_unary = th.instantiate_dt_constructor(sym, ci, dt_args);
                        }
                    }
                }
                if (!c0) continue;
                Term* t_c0 = th.term(c0);

                std::vector<FunctionSymbol*> bin_funs;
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
                    }
                }
                // Order binary recursive functions by dependency (base ops like `add` before `mul`!).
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
                if (bin_funs.size() > 3) bin_funs.resize(3);
                if (bin_preds.size() > 2) bin_preds.resize(2);

                TermVariable* vx = th.create_fresh_term_variable("lm_x", T);
                TermVariable* vy = th.create_fresh_term_variable("lm_y", T);
                TermVariable* vz = th.create_fresh_term_variable("lm_z", T);
                std::array<TermVariable*, 1> g_y{vy};
                std::array<TermVariable*, 2> g_yz{vy, vz};

                // 1. Single-function algebraic laws (right-zero, right-succ, assoc, comm)
                for (FunctionSymbol* f : bin_funs) {
                    if (oracle.budget_exhausted()) break;
                    // `∀x. f(x, c0) = x` or `∀x. f(x, c0) = c0`
                    if (!try_prove_lemma(vx, {}, th.mk_eq(th.term(f, std::array<Term*, 2>{vx, t_c0}), vx))) {
                        try_prove_lemma(vx, {}, th.mk_eq(th.term(f, std::array<Term*, 2>{vx, t_c0}), t_c0));
                    }
                    // `∀x, y. f(x, c1(y)) = c1(f(x, y))`
                    if (c1_unary) {
                        Term* c1y = th.term(c1_unary, vy);
                        Term* lhs = th.term(f, std::array<Term*, 2>{vx, c1y});
                        Term* rhs = th.term(c1_unary, th.term(f, std::array<Term*, 2>{vx, vy}));
                        try_prove_lemma(vx, g_y, th.mk_eq(lhs, rhs));
                    }
                    // `∀x, y, z. f(f(x, y), z) = f(x, f(y, z))`
                    {
                        Term* fxy = th.term(f, std::array<Term*, 2>{vx, vy});
                        Term* fyz = th.term(f, std::array<Term*, 2>{vy, vz});
                        try_prove_lemma(vx, g_yz, th.mk_eq(
                            th.term(f, std::array<Term*, 2>{fxy, vz}),
                            th.term(f, std::array<Term*, 2>{vx, fyz})));
                    }
                    // `∀x, y. f(x, y) = f(y, x)`
                    try_prove_lemma(vx, g_y, th.mk_eq(
                        th.term(f, std::array<Term*, 2>{vx, vy}),
                        th.term(f, std::array<Term*, 2>{vy, vx})));
                }

                // 2. Pairwise laws (e.g. `mul` over `add`: right-succ step & right/left distributivity)
                for (size_t i = 0; i < bin_funs.size() && !oracle.budget_exhausted(); ++i) {
                    for (size_t j = i + 1; j < bin_funs.size() && !oracle.budget_exhausted(); ++j) {
                        FunctionSymbol* f1 = bin_funs[i]; // base op (e.g. add)
                        FunctionSymbol* f2 = bin_funs[j]; // higher op (e.g. mul)
                        if (c1_unary) {
                            Term* c1y = th.term(c1_unary, vy);
                            Term* lhs = th.term(f2, std::array<Term*, 2>{vx, c1y});
                            Term* f2xy = th.term(f2, std::array<Term*, 2>{vx, vy});
                            if (!try_prove_lemma(vx, g_y, th.mk_eq(lhs, th.term(f1, std::array<Term*, 2>{vx, f2xy})))) {
                                try_prove_lemma(vx, g_y, th.mk_eq(lhs, th.term(f1, std::array<Term*, 2>{f2xy, vx})));
                            }
                        }
                        // Right distributivity: `f2(f1(x, y), z) = f1(f2(x, z), f2(y, z))`
                        {
                            Term* lhs = th.term(f2, std::array<Term*, 2>{th.term(f1, std::array<Term*, 2>{vx, vy}), vz});
                            Term* rhs = th.term(f1, std::array<Term*, 2>{
                                th.term(f2, std::array<Term*, 2>{vx, vz}),
                                th.term(f2, std::array<Term*, 2>{vy, vz})});
                            try_prove_lemma(vx, g_yz, th.mk_eq(lhs, rhs));
                        }
                        // Retry commutativity for `f2` now that right-succ & distributivity may be proved!
                        try_prove_lemma(vx, g_y, th.mk_eq(
                            th.term(f2, std::array<Term*, 2>{vx, vy}),
                            th.term(f2, std::array<Term*, 2>{vy, vx})));
                    }
                }

                // 3. Unary-measure homomorphism laws (e.g. `len(app(x, y)) = len(x) + len(y)`)
                for (FunctionSymbol* f : bin_funs) {
                    if (oracle.budget_exhausted()) break;
                    for (FunctionSymbol* m : all_funs) {
                        if (oracle.budget_exhausted()) break;
                        if (m->num_params() != 1 || !m->param_sorts()[0]->real_sort()->equals_sort(T)) continue;
                        if (m->return_sort()->real_sort()->is_int_sort()) {
                            Term* lhs = th.term(m, th.term(f, std::array<Term*, 2>{vx, vy}));
                            Term* rhs = th.term(smtlib::PLUS, std::array<Term*, 2>{th.term(m, vx), th.term(m, vy)});
                            try_prove_lemma(vx, g_y, th.mk_eq(lhs, rhs));
                        }
                    }
                }

                // 4. Binary predicate laws (e.g. `<=`: `∀y. P(0, y)` and `∀x, y. P(x, y) => P(S(x), S(y))`)
                for (FunctionSymbol* p : bin_preds) {
                    if (oracle.budget_exhausted()) break;
                    try_prove_lemma(vy, {}, th.term(p, std::array<Term*, 2>{t_c0, vy}));
                    if (c1_unary) {
                        Term* pxy = th.term(p, std::array<Term*, 2>{vx, vy});
                        Term* pc1 = th.term(p, std::array<Term*, 2>{th.term(c1_unary, vx), th.term(c1_unary, vy)});
                        try_prove_lemma(vy, std::array<TermVariable*, 1>{vx}, th.mk_implies(pxy, pc1));
                    }
                }
            }

            if (!proved_lemmas.empty() && !oracle.budget_exhausted()) {
                // Retry proving the original goal with our newly proved sound lemmas!
                const uint32_t saved_tried = stats_.candidates_tried;
                stats_.candidates_tried = 0;
                bool ok = run_pass(cfg_.subgoal_timeout_ms, /*max_depth_limit=*/1,
                                   /*max_targets=*/3, /*max_variants=*/2, proved_lemmas);
                if (!ok && cfg_.max_depth >= 2 && !oracle.budget_exhausted()) {
                    ok = run_pass(cfg_.subgoal_timeout_ms, cfg_.max_depth,
                                  /*max_targets=*/2, /*max_variants=*/1, proved_lemmas);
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
