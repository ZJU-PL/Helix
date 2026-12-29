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

using detail::extract_int_const;
using detail::mk_int_const;
using detail::unwrap_annot;

namespace {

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


bool is_strict_ctor_subterm(const Term* sub, const Term* sup) {
    if (!sub || !sup || sub == sup) return false;
    sup = unwrap_annot(const_cast<Term*>(sup));
    sub = unwrap_annot(const_cast<Term*>(sub));
    if (!sup->is_application() || !sup->as_app()->function()->is_constructor()) return false;
    std::vector<const Term*> stk;
    for (Term* p : sup->as_app()->parameters()) stk.push_back(unwrap_annot(p));
    while (!stk.empty()) {
        const Term* cur = stk.back();
        stk.pop_back();
        if (!cur) continue;
        if (cur == sub) return true;
        if (cur->is_application() && cur->as_app()->function()->is_constructor()) {
            for (Term* p : cur->as_app()->parameters()) stk.push_back(unwrap_annot(p));
        }
    }
    return false;
}

bool contains_fun_sym(const Term* root, const FunctionSymbol* fn) {
    if (!root || !fn) return false;
    std::unordered_set<const Term*> vis;
    std::vector<const Term*> stk{root};
    while (!stk.empty()) {
        const Term* cur = stk.back();
        stk.pop_back();
        if (!cur || !vis.insert(cur).second) continue;
        if (cur->is_application()) {
            if (cur->as_app()->function() == fn) return true;
            for (Term* p : cur->as_app()->parameters()) stk.push_back(p);
        } else if (cur->is_annotated()) {
            stk.push_back(cur->as_annot()->subterm());
        } else if (cur->is_match()) {
            stk.push_back(cur->as_match()->data_term());
            for (const auto& mc : cur->as_match()->cases()) stk.push_back(mc.body);
        } else if (cur->is_quantified()) {
            stk.push_back(cur->as_quant()->subformula());
        } else if (cur->is_let()) {
            for (Term* v : cur->as_let()->values()) stk.push_back(v);
            stk.push_back(cur->as_let()->subterm());
        }
    }
    return false;
}

// Fast syntactic check: does conjunction `hyps` directly entail `lhs >= min_val`?
bool hyps_entail_lower(std::span<Term* const> hyps, const Term* x, int64_t min_val) {
    bool sees_ge_prev = false;
    bool sees_neq_prev = false;
    for (Term* raw : hyps) {
        Term* h = unwrap_annot(raw);
        if (!h || !h->is_application()) continue;
        bool neg = false;
        while (h->is_application() && h->as_app()->function()->name() == smtlib::NOT &&
               h->as_app()->num_params() == 1) {
            neg = !neg;
            h = unwrap_annot(h->as_app()->parameters()[0]);
        }
        if (!h || !h->is_application() || h->as_app()->num_params() != 2) continue;
        std::string_view nm = h->as_app()->function()->name();
        Term* a = unwrap_annot(h->as_app()->parameters()[0]);
        Term* b = unwrap_annot(h->as_app()->parameters()[1]);
        int64_t c = 0;
        if (neg && nm == smtlib::EQUALS) {
            if ((a == x && extract_int_const(b, c) && c == min_val - 1) ||
                (b == x && extract_int_const(a, c) && c == min_val - 1)) {
                sees_neq_prev = true;
            }
            continue;
        }
        std::string_view eff = nm;
        if (neg) {
            if (nm == smtlib::LEQ) eff = smtlib::GT;
            else if (nm == smtlib::LT) eff = smtlib::GEQ;
            else if (nm == smtlib::GEQ) eff = smtlib::LT;
            else if (nm == smtlib::GT) eff = smtlib::LEQ;
            else continue;
        }
        if (a == x && extract_int_const(b, c)) {
            if (eff == smtlib::GEQ) {
                if (c >= min_val) return true;
                if (c == min_val - 1) sees_ge_prev = true;
            } else if (eff == smtlib::GT) {
                if (c >= min_val - 1) return true;
            }
        } else if (b == x && extract_int_const(a, c)) {
            if (eff == smtlib::LEQ) {
                if (c >= min_val) return true;
                if (c == min_val - 1) sees_ge_prev = true;
            } else if (eff == smtlib::LT) {
                if (c >= min_val - 1) return true;
            }
        }
    }
    return sees_ge_prev && sees_neq_prev;
}

bool hyps_entail_gt_pair(std::span<Term* const> hyps, const Term* x, const Term* y) {
    for (Term* raw : hyps) {
        Term* h = unwrap_annot(raw);
        if (!h || !h->is_application()) continue;
        bool neg = false;
        while (h->is_application() && h->as_app()->function()->name() == smtlib::NOT &&
               h->as_app()->num_params() == 1) {
            neg = !neg;
            h = unwrap_annot(h->as_app()->parameters()[0]);
        }
        if (!h || !h->is_application() || h->as_app()->num_params() != 2) continue;
        std::string_view nm = h->as_app()->function()->name();
        Term* a = unwrap_annot(h->as_app()->parameters()[0]);
        Term* b = unwrap_annot(h->as_app()->parameters()[1]);
        std::string_view eff = nm;
        if (neg) {
            if (nm == smtlib::LEQ) eff = smtlib::GT;
            else if (nm == smtlib::LT) eff = smtlib::GEQ;
            else if (nm == smtlib::GEQ) eff = smtlib::LT;
            else if (nm == smtlib::GT) eff = smtlib::LEQ;
            else continue;
        }
        if (eff == smtlib::GT && a == x && b == y) return true;
        if (eff == smtlib::LT && a == y && b == x) return true;
    }
    return false;
}

bool syntactic_int_strict_decrease(const Term* lhs, const Term* rhs,
                                   std::span<Term* const> hyps, int64_t lower_b) {
    lhs = unwrap_annot(const_cast<Term*>(lhs));
    rhs = unwrap_annot(const_cast<Term*>(rhs));
    if (!lhs || !rhs || !rhs->is_application()) return false;
    auto* app = rhs->as_app();
    const std::string_view nm = app->function()->name();
    if (app->num_params() != 2) return false;
    Term* a = unwrap_annot(app->parameters()[0]);
    Term* b = unwrap_annot(app->parameters()[1]);
    int64_t c = 0;
    if (nm == smtlib::MINUS && a == lhs) {
        if (extract_int_const(b, c) && c >= 1) return true;
        if (hyps_entail_lower(hyps, b, 1)) return true;
    }
    if (nm == smtlib::PLUS) {
        if (a == lhs && extract_int_const(b, c) && c <= -1) return true;
        if (b == lhs && extract_int_const(a, c) && c <= -1) return true;
    }
    if (nm == smtlib::DIV && a == lhs && lower_b >= 0) {
        if (extract_int_const(b, c) && c >= 2) return true;
    }
    if (nm == smtlib::MOD && b == lhs && lower_b == 0) {
        // Under lhs >= 1, SMT-LIB Euclidean mod satisfies 0 <= mod(a, lhs) <= lhs - 1 < lhs!
        return true;
    }
    return false;
}

bool syntactic_int_weak_decrease(const Term* lhs, const Term* rhs,
                                 std::span<Term* const> hyps, int64_t lower_b) {
    if (lhs == rhs) return true;
    if (syntactic_int_strict_decrease(lhs, rhs, hyps, lower_b)) return true;
    rhs = unwrap_annot(const_cast<Term*>(rhs));
    if (!rhs || !rhs->is_application() || rhs->as_app()->num_params() != 2) return false;
    auto* app = rhs->as_app();
    const std::string_view nm = app->function()->name();
    Term* a = unwrap_annot(app->parameters()[0]);
    Term* b = unwrap_annot(app->parameters()[1]);
    int64_t c = 0;
    if (nm == smtlib::MINUS && a == lhs && extract_int_const(b, c) && c >= 0) return true;
    if (nm == smtlib::PLUS && a == lhs && extract_int_const(b, c) && c <= 0) return true;
    return false;
}


} // namespace

bool InductSolver::try_adt_structural(Theory& th,
                                      InductOracle& oracle,
                                      const ActivePositionAnalyzer& active,
                                      const AxiomBundle& axioms,
                                      TermVariable* ind_var,
                                      std::span<TermVariable* const> gen_vars,
                                      Term* body,
                                      uint32_t depth,
                                      uint32_t max_depth_limit,
                                      int64_t subgoal_timeout_ms,
                                      ProvedLemma& out_lemma) {
    Sort* rs = ind_var->sort()->real_sort();
    const bool is_ind_adt = GoalExtractor::is_inductive_adt_sort(rs);
    const bool is_wrap_adt = !is_ind_adt && GoalExtractor::is_wrapper_adt_sort(rs);
    if (!is_ind_adt && !is_wrap_adt) return false;

    SortSymbol* sym = rs->symbol();
    auto dt_args = rs->args();
    const auto& ctors = sym->dt_constructors();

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

    bool used_mutual = false;
    std::vector<SubgoalRecord> trace;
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

        if (mutual_arg_idx >= 0) {
            Sort* mut_s = ctor_arg_sks[static_cast<size_t>(mutual_arg_idx)]->sort()->real_sort();
            SortSymbol* msym = mut_s->symbol();
            auto m_args = mut_s->args();
            const auto& mctors = msym->dt_constructors();
            if (!mctors.empty() && mctors.size() <= 6) {
                bool all_mut_cases_ok = true;
                std::vector<SubgoalRecord> mut_trace;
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
                    std::string mlbl;
                    if (cfg_.enable_proof_trace) {
                        mlbl = "mutual_" + std::string(ctor.name) + "_" + std::string(mctors[mci].name);
                    }
                    LBool mres = discharge_subgoal(th, oracle, active, axioms, m_hyps, m_gen_sks, m_excl, m_concl,
                                                   depth, max_depth_limit, subgoal_timeout_ms, mut_trace, mlbl);
                    if (mres != LBool::UNSAT) {
                        all_mut_cases_ok = false;
                        break;
                    }
                }
                if (all_mut_cases_ok) {
                    used_mutual = true;
                    for (auto& sr : mut_trace) trace.push_back(std::move(sr));
                    continue;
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

        std::string ctor_lbl;
        if (cfg_.enable_proof_trace) {
            ctor_lbl = std::string(rec_arg_sks.empty() ? "base_" : "step_") + std::string(ctor.name);
        }

        LBool sub_res = discharge_subgoal(th, oracle, active, axioms, step_hyps, gen_sks, rec_arg_sks, concl,
                                          depth, /*max_depth_limit=*/depth, subgoal_timeout_ms, trace, ctor_lbl);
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
                std::string split_lbl;
                if (cfg_.enable_proof_trace) split_lbl = ctor_lbl + "_split";
                sub_res = discharge_subgoal(th, oracle, active, axioms, split_hyps, gen_sks, rec_arg_sks, concl,
                                            depth, /*max_depth_limit=*/depth, subgoal_timeout_ms, trace, split_lbl);
                if (sub_res == LBool::SAT) return false;
            }
        }
        // 2-step (strong) ADT structural induction: expand single recursive field `r` one
        // constructor level over `rs` with sound strict-subterm IHs (`IH(inner)` + `IH(r2)`).
        if (sub_res != LBool::UNSAT && depth == 1 && is_ind_adt &&
            rec_arg_sks.size() == 1 && ctors.size() >= 2 && ctors.size() <= 4 &&
            !oracle.budget_exhausted()) {
            size_t rec_pos = 0;
            for (size_t si = 0; si < ctor_arg_sks.size(); ++si) {
                if (ctor_arg_sks[si] == rec_arg_sks[0]) { rec_pos = si; break; }
            }
            bool step2_ok = true;
            std::vector<SubgoalRecord> step2_trace;
            for (size_t ci2 : ctor_order) {
                if (oracle.budget_exhausted()) { step2_ok = false; break; }
                const auto& ctor2 = ctors[ci2];
                FunctionSymbol* cfn2 = th.instantiate_dt_constructor(sym, ci2, dt_args);
                std::vector<Term*> sub_args;
                std::vector<Term*> sub_rec_args;
                sub_args.reserve(ctor2.selector_sorts.size());
                for (Sort* ss2 : ctor2.selector_sorts) {
                    Sort* inst2 = (sym->num_params() > 0) ? ss2->map_sort(dt_args)->real_sort() : ss2->real_sort();
                    Term* s2 = mk_fresh_skolem(th, "a2", inst2);
                    sub_args.push_back(s2);
                    if (inst2->equals_sort(rs)) sub_rec_args.push_back(s2);
                }
                Term* inner_ctor = sub_args.empty() ? static_cast<Term*>(th.term(cfn2))
                                                    : static_cast<Term*>(th.term(cfn2, sub_args));
                std::vector<Term*> outer_args = ctor_arg_sks;
                outer_args[rec_pos] = inner_ctor;
                Term* full_ctor = th.term(cfn, outer_args);

                std::vector<Term*> gsks2;
                gsks2.reserve(gen_vars.size());
                for (TermVariable* gv : gen_vars) gsks2.push_back(mk_fresh_skolem(th, "g2", gv->sort()));

                Term* concl2 = instantiate_formula(th, body, ind_var, full_ctor, gen_vars, gsks2);
                std::vector<Term*> hyps2;
                hyps2.push_back(build_ih(th, body, ind_var, inner_ctor, gen_vars));
                if (!gen_vars.empty()) {
                    hyps2.push_back(instantiate_formula(th, body, ind_var, inner_ctor, gen_vars, gsks2));
                }
                for (Term* sr : sub_rec_args) {
                    hyps2.push_back(build_ih(th, body, ind_var, sr, gen_vars));
                    if (!gen_vars.empty()) {
                        hyps2.push_back(instantiate_formula(th, body, ind_var, sr, gen_vars, gsks2));
                    }
                }
                std::vector<Term*> excl2;
                excl2.push_back(inner_ctor);
                excl2.insert(excl2.end(), sub_rec_args.begin(), sub_rec_args.end());
                std::string s2_lbl;
                if (cfg_.enable_proof_trace) {
                    s2_lbl = "step2_" + std::string(ctor.name) + "_" + std::string(ctor2.name);
                }
                LBool r2 = discharge_subgoal(th, oracle, active, axioms, hyps2, gsks2, excl2, concl2,
                                             depth, /*max_depth_limit=*/depth, subgoal_timeout_ms,
                                             step2_trace, s2_lbl);
                if (r2 != LBool::UNSAT) {
                    step2_ok = false;
                    break;
                }
            }
            if (step2_ok) {
                for (auto& sr : step2_trace) trace.push_back(std::move(sr));
                sub_res = LBool::UNSAT;
            }
        }
        if (sub_res != LBool::UNSAT) {
            if (depth < max_depth_limit && !oracle.budget_exhausted()) {
                sub_res = discharge_subgoal(th, oracle, active, axioms, step_hyps, gen_sks, rec_arg_sks, concl,
                                            depth, max_depth_limit, subgoal_timeout_ms, trace, ctor_lbl);
            }
            if (sub_res != LBool::UNSAT) {
                return false;
            }
        }
    }

    out_lemma.universal_lemma = build_universal_lemma(th, ind_var, gen_vars, body);
    out_lemma.subgoals = std::move(trace);
    out_lemma.scheme = used_mutual ? ProofSchemeKind::MutualAdt : ProofSchemeKind::AdtStructural;
    out_lemma.scheme_target = std::string(ind_var->name());
    return true;
}

bool InductSolver::try_adt_simultaneous_pair(Theory& th,
                                             InductOracle& oracle,
                                             const ActivePositionAnalyzer& active,
                                             const AxiomBundle& axioms,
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

    std::vector<SubgoalRecord> trace;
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
            std::string plbl;
            if (cfg_.enable_proof_trace) {
                plbl = "pair_" + std::string(ctors1[c1].name) + "_" + std::string(ctors2[c2].name);
            }
            LBool r = discharge_subgoal(th, oracle, active, axioms, hyps, gsks, excl, concl,
                                        /*depth=*/1, /*max_depth_limit=*/1, subgoal_timeout_ms, trace, plbl);
            if (r != LBool::UNSAT) return false;
        }
    }

    std::vector<TermVariable*> all_vars;
    all_vars.reserve(2 + gen_vars.size());
    all_vars.push_back(var1);
    all_vars.push_back(var2);
    all_vars.insert(all_vars.end(), gen_vars.begin(), gen_vars.end());
    out_lemma.universal_lemma = th.forall(all_vars, body);
    out_lemma.subgoals = std::move(trace);
    out_lemma.scheme = ProofSchemeKind::SimultaneousPair;
    out_lemma.scheme_target = std::string(var1->name()) + "_" + std::string(var2->name());
    return true;
}

// ============================================================================
// Functional Induction (`try_functional_induction`)
// Follows the recursive function's exhaustive branch conditions & recursive call
// arguments, conservatively verifying global well-foundedness (ADT structural
// subterm, bounded non-negative Int measure, difference/sum Int measure, or
// lexicographic pair decrease) before discharging every branch subgoal.
// ============================================================================
bool InductSolver::try_functional_induction(Theory& th,
                                            InductOracle& oracle,
                                            const ActivePositionAnalyzer& active,
                                            const AxiomBundle& axioms,
                                            const FunctionalScheme& scheme,
                                            std::span<TermVariable* const> ind_params,
                                            std::span<TermVariable* const> gen_vars,
                                            Term* body,
                                            const std::vector<Term*>& domain_guards,
                                            int64_t subgoal_timeout_ms,
                                            ProvedLemma& out_lemma) {
    if (!scheme.fn || scheme.branches.size() < 2 || ind_params.size() != scheme.params.size() ||
        oracle.budget_exhausted()) {
        return false;
    }

    const size_t k = scheme.params.size();

    // Instantiate each branch's variables with fresh Skolems ONCE so we can verify
    // well-foundedness and discharge every branch cleanly over closed terms.
    struct InstBranch {
        std::vector<Term*> patterns;               // length k
        std::vector<Term*> guard_hyps;             // G(patterns)
        std::vector<Term*> cond_hyps;              // C_i
        std::vector<Term*> all_hyps;               // G(patterns) ∪ C_i
        std::vector<std::vector<Term*>> rec_calls; // R_i (each length k)
        std::vector<Term*> branch_sks;
    };

    std::vector<InstBranch> ibrs;
    ibrs.reserve(scheme.branches.size());
    size_t total_rec_calls = 0;

    for (const FunctionalBranch& fb : scheme.branches) {
        InstBranch ib;
        std::unordered_map<TermVariable*, Term*> bsub;
        bsub.reserve(fb.branch_vars.size() * 2 + 1);
        for (TermVariable* bv : fb.branch_vars) {
            Term* sk = mk_fresh_skolem(th, "fb", bv->sort());
            bsub[bv] = sk;
            ib.branch_sks.push_back(sk);
        }
        ib.patterns.reserve(k);
        for (Term* p : fb.param_patterns) {
            ib.patterns.push_back(substitute_term(th, p, bsub));
        }
        for (Term* c : fb.path_conds) {
            Term* sc = substitute_term(th, c, bsub);
            if (sc && sc != th.true_term()) ib.cond_hyps.push_back(sc);
        }
        // Instantiate domain guards G(p_0..p_{k-1}) at `ib.patterns`.
        std::unordered_map<TermVariable*, Term*> psub;
        for (size_t j = 0; j < k; ++j) psub[ind_params[j]] = ib.patterns[j];
        for (Term* g : domain_guards) {
            Term* sg = substitute_term(th, g, psub);
            if (sg && sg != th.true_term()) ib.guard_hyps.push_back(sg);
        }
        ib.all_hyps = ib.guard_hyps;
        ib.all_hyps.insert(ib.all_hyps.end(), ib.cond_hyps.begin(), ib.cond_hyps.end());

        for (const auto& rc : fb.rec_calls) {
            if (rc.size() != k) return false;
            std::vector<Term*> irc;
            irc.reserve(k);
            for (Term* a : rc) irc.push_back(substitute_term(th, a, bsub));
            ib.rec_calls.push_back(std::move(irc));
            ++total_rec_calls;
        }
        ibrs.push_back(std::move(ib));
    }
    if (total_rec_calls == 0 || total_rec_calls > 24) return false;

    // ------------------------------------------------------------------------
    // Step 1: Conservative Global Well-Foundedness Verification
    // Build candidate globally fixed well-founded coordinate measures (into (ℕ, <)):
    //   - AdtSize(j)          : strict structural subterm on ADT arg j
    //   - IntLower(j, b)      : max(0, x_j - b)
    //   - IntUpperConst(j, U) : max(0, U - x_j)
    //   - IntUpperParam(j, l) : max(0, x_l - x_j) when param l is invariant
    //   - IntDiff(j1, j2)     : max(0, x_{j1} - x_{j2})
    // Check single measure, sum pair (M1 + M2), or lexicographic pair (M1, M2)!
    // ------------------------------------------------------------------------
    enum class MeasureKind : uint8_t { AdtSize, IntLower, IntUpperConst, IntUpperParam, IntDiff };
    struct CoordMeasure {
        MeasureKind kind = MeasureKind::AdtSize;
        size_t j1 = 0;
        size_t j2 = 0;
        int64_t bound = 0;
    };

    std::vector<CoordMeasure> measures;

    // Identify invariant parameters (`pat[l]` unchanged in every recursive call of every branch).
    std::vector<bool> param_invariant(k, true);
    for (size_t j = 0; j < k; ++j) {
        for (const InstBranch& ib : ibrs) {
            for (const auto& rc : ib.rec_calls) {
                if (rc[j] != ib.patterns[j]) { param_invariant[j] = false; break; }
            }
            if (!param_invariant[j]) break;
        }
    }

    for (size_t j = 0; j < k; ++j) {
        Sort* rs = ind_params[j]->sort()->real_sort();
        if (GoalExtractor::is_inductive_adt_sort(rs)) {
            measures.push_back(CoordMeasure{MeasureKind::AdtSize, j, 0, 0});
        } else if (rs->is_int_sort()) {
            // Collect candidate constant lower/upper bounds for parameter j.
            std::vector<int64_t> lb_cands{0, -1};
            std::vector<int64_t> ub_cands;
            auto add_lb = [&](int64_t b) {
                if (lb_cands.size() >= 5) return;
                if (std::find(lb_cands.begin(), lb_cands.end(), b) == lb_cands.end()) lb_cands.push_back(b);
            };
            auto add_ub = [&](int64_t u) {
                if (ub_cands.size() >= 3) return;
                if (std::find(ub_cands.begin(), ub_cands.end(), u) == ub_cands.end()) ub_cands.push_back(u);
            };
            for (const InstBranch& ib : ibrs) {
                if (ib.rec_calls.empty()) continue;
                for (Term* raw : ib.all_hyps) {
                    Term* h = unwrap_annot(raw);
                    while (h && h->is_application() && h->as_app()->function()->name() == smtlib::NOT &&
                           h->as_app()->num_params() == 1) {
                        h = unwrap_annot(h->as_app()->parameters()[0]);
                    }
                    if (!h || !h->is_application() || h->as_app()->num_params() != 2) continue;
                    Term* a = unwrap_annot(h->as_app()->parameters()[0]);
                    Term* b = unwrap_annot(h->as_app()->parameters()[1]);
                    int64_t c = 0;
                    if ((a == ib.patterns[j] && extract_int_const(b, c)) ||
                        (b == ib.patterns[j] && extract_int_const(a, c))) {
                        if (c >= -16 && c <= 16) {
                            add_lb(c);
                            if (c > -16) add_lb(c - 1);
                            add_ub(c);
                            if (c < 16) add_ub(c + 1);
                        }
                    }
                }
            }
            for (int64_t b : lb_cands) {
                measures.push_back(CoordMeasure{MeasureKind::IntLower, j, 0, b});
            }
            for (int64_t u : ub_cands) {
                measures.push_back(CoordMeasure{MeasureKind::IntUpperConst, j, 0, u});
            }
            for (size_t l = 0; l < k; ++l) {
                if (l != j && param_invariant[l] && ind_params[l]->sort()->real_sort()->is_int_sort()) {
                    measures.push_back(CoordMeasure{MeasureKind::IntUpperParam, j, l, 0});
                }
            }
        }
    }

    // Add Int difference measures `max(0, x_{j1} - x_{j2})` for pairs of Int params!
    if (k >= 2 && k <= 4) {
        for (size_t j1 = 0; j1 < k; ++j1) {
            if (!ind_params[j1]->sort()->real_sort()->is_int_sort()) continue;
            for (size_t j2 = 0; j2 < k; ++j2) {
                if (j1 == j2 || !ind_params[j2]->sort()->real_sort()->is_int_sort()) continue;
                measures.push_back(CoordMeasure{MeasureKind::IntDiff, j1, j2, 0});
            }
        }
    }

    enum class OrderRel : uint8_t { Incomp = 0, Weak = 1, Strict = 2 };
    size_t lia_checks = 0;
    constexpr size_t kMaxLiaWfChecks = 12;

    auto pure_lia_implies = [&](std::span<Term* const> hyps, Term* goal_pred) -> bool {
        if (lia_checks >= kMaxLiaWfChecks || oracle.budget_exhausted()) return false;
        if (contains_fun_sym(goal_pred, scheme.fn)) return false;
        ++lia_checks;
        std::vector<Term*> q;
        q.reserve(hyps.size() + 1);
        for (Term* h : hyps) {
            if (h && !contains_fun_sym(h, scheme.fn) && !term_contains_quantifier(h)) q.push_back(h);
        }
        q.push_back(util_not(th, goal_pred));
        return oracle.check_unsat({}, q, /*timeout_ms=*/35, /*emit_unfold_hints=*/false) == LBool::UNSAT;
    };

    auto eval_measure_rel = [&](const CoordMeasure& m, const InstBranch& ib,
                                const std::vector<Term*>& rc) -> OrderRel {
        switch (m.kind) {
            case MeasureKind::AdtSize: {
                Term* lhs = ib.patterns[m.j1];
                Term* rhs = rc[m.j1];
                if (is_strict_ctor_subterm(rhs, lhs)) return OrderRel::Strict;
                if (rhs == lhs) return OrderRel::Weak;
                return OrderRel::Incomp;
            }
            case MeasureKind::IntLower: {
                Term* lhs = ib.patterns[m.j1];
                Term* rhs = rc[m.j1];
                if (rhs == lhs) return OrderRel::Weak;
                const bool lb_ok = hyps_entail_lower(ib.all_hyps, lhs, m.bound + 1);
                if (lb_ok && syntactic_int_strict_decrease(lhs, rhs, ib.all_hyps, m.bound)) {
                    return OrderRel::Strict;
                }
                if (syntactic_int_weak_decrease(lhs, rhs, ib.all_hyps, m.bound)) {
                    // Check if pure LIA can prove strict decrease!
                    Term* ge_bp1 = th.term(smtlib::GEQ, std::array<Term*, 2>{lhs, mk_int_const(th, m.bound + 1)});
                    Term* lhs_m1 = th.term(smtlib::MINUS, std::array<Term*, 2>{lhs, th.numeral(1, th.int_sort())});
                    Term* le_lm1 = th.term(smtlib::LEQ, std::array<Term*, 2>{rhs, lhs_m1});
                    if (pure_lia_implies(ib.all_hyps, th.mk_and(ge_bp1, le_lm1))) {
                        return OrderRel::Strict;
                    }
                    return OrderRel::Weak;
                }
                if (!contains_fun_sym(rhs, scheme.fn)) {
                    Term* ge_bp1 = th.term(smtlib::GEQ, std::array<Term*, 2>{lhs, mk_int_const(th, m.bound + 1)});
                    Term* lhs_m1 = th.term(smtlib::MINUS, std::array<Term*, 2>{lhs, th.numeral(1, th.int_sort())});
                    Term* le_lm1 = th.term(smtlib::LEQ, std::array<Term*, 2>{rhs, lhs_m1});
                    if (pure_lia_implies(ib.all_hyps, th.mk_and(ge_bp1, le_lm1))) {
                        return OrderRel::Strict;
                    }
                    Term* le_l = th.term(smtlib::LEQ, std::array<Term*, 2>{rhs, lhs});
                    if (pure_lia_implies(ib.all_hyps, le_l)) {
                        return OrderRel::Weak;
                    }
                }
                return OrderRel::Incomp;
            }
            case MeasureKind::IntUpperConst:
            case MeasureKind::IntUpperParam: {
                Term* lhs = ib.patterns[m.j1];
                Term* rhs = rc[m.j1];
                if (rhs == lhs) return OrderRel::Weak;
                Term* u_term = (m.kind == MeasureKind::IntUpperConst)
                                   ? mk_int_const(th, m.bound)
                                   : ib.patterns[m.j2];
                if (m.kind == MeasureKind::IntUpperParam && rc[m.j2] != ib.patterns[m.j2]) {
                    return OrderRel::Incomp;
                }
                if (!contains_fun_sym(rhs, scheme.fn)) {
                    Term* u_m1 = th.term(smtlib::MINUS, std::array<Term*, 2>{u_term, th.numeral(1, th.int_sort())});
                    Term* lhs_p1 = th.term(smtlib::PLUS, std::array<Term*, 2>{lhs, th.numeral(1, th.int_sort())});
                    Term* strict_p = th.mk_and(
                        th.term(smtlib::LEQ, std::array<Term*, 2>{lhs, u_m1}),
                        th.term(smtlib::GEQ, std::array<Term*, 2>{rhs, lhs_p1}));
                    if (pure_lia_implies(ib.all_hyps, strict_p)) return OrderRel::Strict;
                    if (pure_lia_implies(ib.all_hyps, th.term(smtlib::GEQ, std::array<Term*, 2>{rhs, lhs}))) {
                        return OrderRel::Weak;
                    }
                }
                return OrderRel::Incomp;
            }
            case MeasureKind::IntDiff: {
                Term* x = ib.patterns[m.j1];
                Term* y = ib.patterns[m.j2];
                Term* rx = rc[m.j1];
                Term* ry = rc[m.j2];
                if (rx == x && ry == y) return OrderRel::Weak;
                // Fast syntactic check for `ite (<= x y) base (f (- x y) y)` with `y >= 1`!
                if (ry == y && hyps_entail_gt_pair(ib.all_hyps, x, y) &&
                    rx->is_application() && rx->as_app()->function()->name() == smtlib::MINUS &&
                    rx->as_app()->num_params() == 2 &&
                    unwrap_annot(rx->as_app()->parameters()[0]) == x &&
                    unwrap_annot(rx->as_app()->parameters()[1]) == y &&
                    hyps_entail_lower(ib.all_hyps, y, 1)) {
                    return OrderRel::Strict;
                }
                if (!contains_fun_sym(rx, scheme.fn) && !contains_fun_sym(ry, scheme.fn)) {
                    Term* d_cur = th.term(smtlib::MINUS, std::array<Term*, 2>{x, y});
                    Term* d_nxt = th.term(smtlib::MINUS, std::array<Term*, 2>{rx, ry});
                    Term* d_m1 = th.term(smtlib::MINUS, std::array<Term*, 2>{d_cur, th.numeral(1, th.int_sort())});
                    Term* strict_p = th.mk_and(
                        th.term(smtlib::GEQ, std::array<Term*, 2>{d_cur, th.numeral(1, th.int_sort())}),
                        th.term(smtlib::LEQ, std::array<Term*, 2>{d_nxt, d_m1}));
                    if (pure_lia_implies(ib.all_hyps, strict_p)) return OrderRel::Strict;
                    if (pure_lia_implies(ib.all_hyps, th.term(smtlib::LEQ, std::array<Term*, 2>{d_nxt, d_cur}))) {
                        return OrderRel::Weak;
                    }
                }
                return OrderRel::Incomp;
            }
        }
        return OrderRel::Incomp;
    };

    // Flatten call list & compute relation matrix lazily!
    std::vector<std::pair<size_t, size_t>> flat_calls;
    flat_calls.reserve(total_rec_calls);
    for (size_t bi = 0; bi < ibrs.size(); ++bi) {
        for (size_t ci = 0; ci < ibrs[bi].rec_calls.size(); ++ci) {
            flat_calls.emplace_back(bi, ci);
        }
    }

    bool well_founded = false;
    std::vector<std::vector<OrderRel>> mat(measures.size(), std::vector<OrderRel>(flat_calls.size(), OrderRel::Incomp));
    std::vector<bool> mat_computed(measures.size(), false);

    auto ensure_row = [&](size_t mi) {
        if (mat_computed[mi]) return;
        mat_computed[mi] = true;
        for (size_t ci = 0; ci < flat_calls.size(); ++ci) {
            const auto [bi, rci] = flat_calls[ci];
            mat[mi][ci] = eval_measure_rel(measures[mi], ibrs[bi], ibrs[bi].rec_calls[rci]);
        }
    };

    // 1. Single coordinate measure strictly decreasing on ALL recursive calls:
    for (size_t mi = 0; mi < measures.size() && !well_founded; ++mi) {
        ensure_row(mi);
        bool all_strict = true;
        for (OrderRel r : mat[mi]) {
            if (r != OrderRel::Strict) { all_strict = false; break; }
        }
        if (all_strict) well_founded = true;
    }

    // 2. Sum measure (M1 + M2) or Lexicographic pair (M1, M2):
    if (!well_founded && measures.size() >= 2) {
        for (size_t m1 = 0; m1 < measures.size() && !well_founded; ++m1) {
            ensure_row(m1);
            // Quick filter: m1 must be at least Weak on every call for lex, or Strict on at least 1 call for sum.
            bool all_weak_m1 = true;
            bool any_strict_m1 = false;
            for (OrderRel r : mat[m1]) {
                if (r == OrderRel::Incomp) all_weak_m1 = false;
                if (r == OrderRel::Strict) any_strict_m1 = true;
            }
            if (!any_strict_m1) continue;

            for (size_t m2 = 0; m2 < measures.size() && !well_founded; ++m2) {
                if (m1 == m2) continue;
                ensure_row(m2);
                // Lexicographic (m1, m2):
                if (all_weak_m1) {
                    bool lex_ok = true;
                    for (size_t ci = 0; ci < flat_calls.size(); ++ci) {
                        if (mat[m1][ci] == OrderRel::Strict) continue;
                        if (mat[m1][ci] == OrderRel::Weak && mat[m2][ci] == OrderRel::Strict) continue;
                        lex_ok = false;
                        break;
                    }
                    if (lex_ok) { well_founded = true; break; }
                }
                // Sum (m1 + m2): every call has one Strict and the other >= Weak!
                if (m1 < m2) {
                    bool sum_ok = true;
                    for (size_t ci = 0; ci < flat_calls.size(); ++ci) {
                        const bool ok1 = (mat[m1][ci] == OrderRel::Strict && mat[m2][ci] != OrderRel::Incomp);
                        const bool ok2 = (mat[m2][ci] == OrderRel::Strict && mat[m1][ci] != OrderRel::Incomp);
                        if (!ok1 && !ok2) { sum_ok = false; break; }
                    }
                    if (sum_ok) { well_founded = true; break; }
                }
            }
        }
    }

    if (!well_founded) return false;
    ++stats_.functional_attempts;

    // ------------------------------------------------------------------------
    // Step 2: Discharge EVERY branch subgoal (base branches first to fail fast!)
    // ------------------------------------------------------------------------
    std::vector<size_t> br_order;
    br_order.reserve(ibrs.size());
    for (size_t i = 0; i < ibrs.size(); ++i) {
        if (ibrs[i].rec_calls.empty()) br_order.push_back(i);
    }
    for (size_t i = 0; i < ibrs.size(); ++i) {
        if (!ibrs[i].rec_calls.empty()) br_order.push_back(i);
    }

    Term* guarded_body = domain_guards.empty()
                             ? body
                             : th.mk_implies(domain_guards.size() == 1 ? domain_guards[0]
                                                                       : static_cast<Term*>(th.mk_and(domain_guards)),
                                             body);

    auto inst_tuple = [&](Term* formula, std::span<Term* const> pvals, std::span<Term* const> gvals) -> Term* {
        std::unordered_map<TermVariable*, Term*> sm;
        sm.reserve((k + gen_vars.size()) * 2 + 2);
        for (size_t j = 0; j < k; ++j) sm[ind_params[j]] = pvals[j];
        for (size_t g = 0; g < gen_vars.size() && g < gvals.size(); ++g) sm[gen_vars[g]] = gvals[g];
        return substitute_term(th, formula, sm);
    };

    std::vector<SubgoalRecord> trace;
    for (size_t bi : br_order) {
        if (oracle.budget_exhausted()) return false;
        const InstBranch& ib = ibrs[bi];

        std::vector<Term*> gsks;
        gsks.reserve(gen_vars.size());
        for (TermVariable* gv : gen_vars) gsks.push_back(mk_fresh_skolem(th, "fg", gv->sort()));

        Term* concl = inst_tuple(body, ib.patterns, gsks);

        std::vector<Term*> step_hyps = ib.all_hyps;
        for (const auto& rc : ib.rec_calls) {
            std::unordered_map<TermVariable*, Term*> sm;
            for (size_t j = 0; j < k; ++j) sm[ind_params[j]] = rc[j];
            Term* ih_body = substitute_term(th, guarded_body, sm);
            step_hyps.push_back(gen_vars.empty() ? ih_body : static_cast<Term*>(th.forall(gen_vars, ih_body)));
            if (!gen_vars.empty()) {
                step_hyps.push_back(inst_tuple(guarded_body, rc, gsks));
            }
        }

        std::string blbl;
        if (cfg_.enable_proof_trace) {
            blbl = (ib.rec_calls.empty() ? "base_branch_" : "step_branch_") + std::to_string(bi);
        }
        LBool r = discharge_subgoal(th, oracle, active, axioms, step_hyps, gsks, ib.branch_sks, concl,
                                    /*depth=*/1, /*max_depth_limit=*/1, subgoal_timeout_ms, trace, blbl);
        if (r != LBool::UNSAT) return false;
    }

    std::vector<TermVariable*> all_vars;
    all_vars.reserve(k + gen_vars.size());
    all_vars.insert(all_vars.end(), ind_params.begin(), ind_params.end());
    all_vars.insert(all_vars.end(), gen_vars.begin(), gen_vars.end());
    out_lemma.universal_lemma = th.forall(all_vars, guarded_body);
    out_lemma.subgoals = std::move(trace);
    out_lemma.scheme = ProofSchemeKind::FunctionalInduction;
    out_lemma.scheme_target = std::string(scheme.fn->name());
    return true;
}

bool InductSolver::try_int_upward(Theory& th,
                                  InductOracle& oracle,
                                  const ActivePositionAnalyzer& active,
                                  const AxiomBundle& axioms,
                                  TermVariable* ind_var,
                                  std::span<TermVariable* const> gen_vars,
                                  Term* body,
                                  Term* base_term,
                                  uint32_t depth,
                                  uint32_t max_depth_limit,
                                  int64_t subgoal_timeout_ms,
                                  ProvedLemma& out_lemma) {
    if (oracle.budget_exhausted() || !bound_free_of_vars(base_term, ind_var, gen_vars)) return false;

    std::vector<SubgoalRecord> base_trace;
    // 1. Base case: `∀gen_vars. body[ind_var := base_term]`
    {
        std::vector<Term*> gen_sks;
        gen_sks.reserve(gen_vars.size());
        for (TermVariable* gv : gen_vars) gen_sks.push_back(mk_fresh_skolem(th, "gb", gv->sort()));
        Term* base_concl = instantiate_formula(th, body, ind_var, base_term, gen_vars, gen_sks);
        if (discharge_subgoal(th, oracle, active, axioms, {}, gen_sks, {}, base_concl,
                              depth, max_depth_limit, subgoal_timeout_ms, base_trace, "base") != LBool::UNSAT) {
            return false;
        }
    }

    std::vector<SubgoalRecord> step_trace;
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
                                           depth, max_depth_limit, subgoal_timeout_ms, step_trace, "step");
        if (step_res == LBool::SAT) return false;

        // Mixed Int + ADT: if direct step failed and any generalized Skolem has a DT sort
        // (e.g. `take(k+1, xs)`), emit 1-step sound DT constructor exhaustion + synchronous IH!
        if (step_res != LBool::UNSAT && !gen_sks.empty() && !oracle.budget_exhausted()) {
            std::vector<Term*> split_hyps = step_hyps;
            std::vector<Term*> desc_gen_sks = gen_sks;
            size_t split_cnt = 0;
            bool any_desc = false;
            for (size_t gi = 0; gi < gen_sks.size() && split_cnt < 2; ++gi) {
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
                    for (Sort* ss : gctors[gci].selector_sorts) {
                        Sort* inst_s = (gsym->num_params() > 0) ? ss->map_sort(gargs)->real_sort() : ss->real_sort();
                        Term* cs = mk_fresh_skolem(th, "ics", inst_s);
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
                if (any_desc) {
                    split_hyps.push_back(instantiate_formula(th, body, ind_var, k_sk, gen_vars, desc_gen_sks));
                }
                step_res = discharge_subgoal(th, oracle, active, axioms, split_hyps, gen_sks, excl_k, step_concl,
                                             depth, /*max_depth_limit=*/depth, subgoal_timeout_ms, step_trace, "step_split");
                if (step_res == LBool::SAT) return false;
            }
        }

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
                                  depth, max_depth_limit, subgoal_timeout_ms, step_trace, "step_strong") != LBool::UNSAT) {
                ProvedLemma step2_lem;
                if (try_int_upward_step2(th, oracle, active, axioms, ind_var, gen_vars, body,
                                         base_term, depth, max_depth_limit, subgoal_timeout_ms, step2_lem)) {
                    out_lemma.universal_lemma = step2_lem.universal_lemma;
                    out_lemma.scheme = ProofSchemeKind::IntUpwardStep2;
                    out_lemma.scheme_target = std::string(ind_var->name());
                    if (cfg_.enable_proof_trace) {
                        for (auto& sr : base_trace) sr.trace_label = "base_0";
                    }
                    out_lemma.subgoals = std::move(base_trace);
                    for (auto& sr : step2_lem.subgoals) out_lemma.subgoals.push_back(std::move(sr));
                    return true;
                }
                return false;
            }
        }
    }

    Term* guard = th.term(smtlib::GEQ, std::array<Term*, 2>{ind_var, base_term});
    Term* guarded_body = th.mk_implies(guard, body);
    out_lemma.universal_lemma = build_universal_lemma(th, ind_var, gen_vars, guarded_body);
    out_lemma.scheme = ProofSchemeKind::IntUpward;
    out_lemma.scheme_target = std::string(ind_var->name());
    out_lemma.subgoals = std::move(base_trace);
    for (auto& sr : step_trace) out_lemma.subgoals.push_back(std::move(sr));
    return true;
}

bool InductSolver::try_int_upward_step2(Theory& th,
                                        InductOracle& oracle,
                                        const ActivePositionAnalyzer& active,
                                        const AxiomBundle& axioms,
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

    std::vector<SubgoalRecord> trace;
    // Base 1: `∀gen_vars. body[ind_var := base_term + 1]`
    {
        std::vector<Term*> gen_sks;
        gen_sks.reserve(gen_vars.size());
        for (TermVariable* gv : gen_vars) gen_sks.push_back(mk_fresh_skolem(th, "gb1", gv->sort()));
        Term* base1_concl = instantiate_formula(th, body, ind_var, base_plus_1, gen_vars, gen_sks);
        if (discharge_subgoal(th, oracle, active, axioms, {}, gen_sks, {}, base1_concl,
                              depth, max_depth_limit, subgoal_timeout_ms, trace, "base_1") != LBool::UNSAT) {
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
                              depth, max_depth_limit, subgoal_timeout_ms, trace, "step2") != LBool::UNSAT) {
            return false;
        }
    }

    Term* guard = th.term(smtlib::GEQ, std::array<Term*, 2>{ind_var, base_term});
    Term* guarded_body = th.mk_implies(guard, body);
    out_lemma.universal_lemma = build_universal_lemma(th, ind_var, gen_vars, guarded_body);
    out_lemma.scheme = ProofSchemeKind::IntUpwardStep2;
    out_lemma.scheme_target = std::string(ind_var->name());
    out_lemma.subgoals = std::move(trace);
    return true;
}

bool InductSolver::try_int_downward(Theory& th,
                                    InductOracle& oracle,
                                    const ActivePositionAnalyzer& active,
                                    const AxiomBundle& axioms,
                                    TermVariable* ind_var,
                                    std::span<TermVariable* const> gen_vars,
                                    Term* body,
                                    Term* base_term,
                                    uint32_t depth,
                                    uint32_t max_depth_limit,
                                    int64_t subgoal_timeout_ms,
                                    ProvedLemma& out_lemma) {
    if (oracle.budget_exhausted() || !bound_free_of_vars(base_term, ind_var, gen_vars)) return false;

    std::vector<SubgoalRecord> trace;
    {
        std::vector<Term*> gen_sks;
        gen_sks.reserve(gen_vars.size());
        for (TermVariable* gv : gen_vars) gen_sks.push_back(mk_fresh_skolem(th, "gb", gv->sort()));
        Term* base_concl = instantiate_formula(th, body, ind_var, base_term, gen_vars, gen_sks);
        if (discharge_subgoal(th, oracle, active, axioms, {}, gen_sks, {}, base_concl,
                              depth, max_depth_limit, subgoal_timeout_ms, trace, "base") != LBool::UNSAT) {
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
                                           depth, max_depth_limit, subgoal_timeout_ms, trace, "step");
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
                                  depth, max_depth_limit, subgoal_timeout_ms, trace, "step_strong") != LBool::UNSAT) {
                return false;
            }
        }
    }

    Term* guard = th.term(smtlib::LEQ, std::array<Term*, 2>{ind_var, base_term});
    Term* guarded_body = th.mk_implies(guard, body);
    out_lemma.universal_lemma = build_universal_lemma(th, ind_var, gen_vars, guarded_body);
    out_lemma.scheme = ProofSchemeKind::IntDownward;
    out_lemma.scheme_target = std::string(ind_var->name());
    out_lemma.subgoals = std::move(trace);
    return true;
}

bool InductSolver::try_int_bidirectional(Theory& th,
                                         InductOracle& oracle,
                                         const ActivePositionAnalyzer& active,
                                         const AxiomBundle& axioms,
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
        out_lemma.scheme = ProofSchemeKind::IntBidirectional;
        out_lemma.scheme_target = std::string(ind_var->name());
        if (cfg_.enable_proof_trace) {
            for (auto& sr : up_lemma.subgoals) sr.trace_label = "up_" + sr.trace_label;
            for (auto& sr : down_lemma.subgoals) sr.trace_label = "down_" + sr.trace_label;
        }
        out_lemma.subgoals = std::move(up_lemma.subgoals);
        for (auto& sr : down_lemma.subgoals) out_lemma.subgoals.push_back(std::move(sr));
        return true;
    }
    out_lemma = std::move(up_lemma);
    return true;
}

bool InductSolver::prove_by_induction(Theory& th,
                                      InductOracle& oracle,
                                      const ActivePositionAnalyzer& active,
                                      const AxiomBundle& axioms,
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
    if (cfg_.enable_adt_induction &&
        (GoalExtractor::is_inductive_adt_sort(rs) || GoalExtractor::is_wrapper_adt_sort(rs))) {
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


} // namespace helix::induct
