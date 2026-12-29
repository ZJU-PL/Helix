#include "induct/induct_solver.hpp"

#include "induct/induct_analyze.hpp"
#include "induct/induct_oracle.hpp"
#include "logic/function_symbol.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"

#include <algorithm>
#include <array>
#include <cctype>
#include <cstdint>
#include <limits>
#include <optional>
#include <sstream>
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

bool extract_int_const(const Term* t, int64_t& val) {
    if (!t) return false;
    t = unwrap_annot(const_cast<Term*>(t));
    if (t->is_constant() && t->as_const()->is_numeral()) {
        const BigInt bi = t->as_const()->as_bigint();
        if (bi.fits_i64()) {
            val = bi.to_i64();
            return true;
        }
        return false;
    }
    if (t->is_application()) {
        const auto* app = t->as_app();
        if (app->function()->name() == smtlib::MINUS && app->num_params() == 1) {
            int64_t inner = 0;
            if (extract_int_const(app->parameters()[0], inner) && inner != INT64_MIN) {
                val = -inner;
                return true;
            }
        }
    }
    return false;
}

Term* mk_int_const(Theory& th, int64_t v) {
    if (v >= 0) return th.numeral(v, th.int_sort());
    if (v == INT64_MIN) return th.numeral(BigInt(v), th.int_sort());
    return th.term(smtlib::MINUS, std::array<Term*, 1>{th.numeral(-v, th.int_sort())});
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

// ============================================================================
// TSTP Formula & Comment Formatting Helpers (for InductProofTrace)
// ============================================================================

std::string sanitize_tstp_comment(std::string_view raw, size_t max_len = 512) {
    std::string out;
    out.reserve(std::min(raw.size(), max_len) + 8);
    for (size_t i = 0; i < raw.size(); ++i) {
        if (out.size() >= max_len) {
            out.append(" ...");
            break;
        }
        char c = raw[i];
        if (c == '\n' || c == '\r' || c == '\t') {
            if (out.empty() || out.back() != ' ') out.push_back(' ');
        } else {
            out.push_back(c);
        }
    }
    return out;
}

std::string sanitize_tstp_lower_ident(std::string_view raw, std::string_view fallback) {
    std::string out;
    out.reserve(raw.size() + 2);
    for (unsigned char c : raw) {
        if (std::isalnum(c)) {
            out.push_back(static_cast<char>(std::tolower(c)));
        } else if (c == '_' || c == '-' || c == '.') {
            if (!out.empty() && out.back() != '_') out.push_back('_');
        }
    }
    while (!out.empty() && out.back() == '_') out.pop_back();
    if (out.empty()) return std::string(fallback);
    if (!(out[0] >= 'a' && out[0] <= 'z')) {
        out.insert(out.begin(), 's');
        out.insert(out.begin() + 1, '_');
    }
    if (out.size() > 48) out.resize(48);
    return out;
}

std::string tstp_atomic_word(std::string_view s) {
    if (s.empty()) return "'sym'";
    bool is_lower = (s[0] >= 'a' && s[0] <= 'z');
    if (is_lower) {
        for (unsigned char c : s) {
            if (!(std::isalnum(c) || c == '_')) {
                is_lower = false;
                break;
            }
        }
    }
    if (is_lower) return std::string(s);

    std::string out;
    out.reserve(s.size() + 4);
    out.push_back('\'');
    for (char c : s) {
        if (c == '\n' || c == '\r') {
            out.push_back(' ');
        } else if (c == '\\' || c == '\'') {
            out.push_back('\\');
            out.push_back(c);
        } else {
            out.push_back(c);
        }
    }
    out.push_back('\'');
    return out;
}

std::string_view tester_ctor_name_str(const FunctionSymbol* fn) noexcept {
    if (!fn || !fn->is_tester()) return {};
    if (!fn->indices().empty()) return fn->indices()[0];
    std::string_view nm = fn->name();
    if (nm.size() > 3 && nm.substr(0, 3) == "is-") return nm.substr(3);
    return {};
}

class TstpTermPrinter {
public:
    std::string format_formula(const Term* t) {
        budget_ = 4096;
        return print_formula(t, 0);
    }

private:
    static constexpr int kMaxDepth = 48;

    std::string assign_var(const TermVariable* v) {
        std::string base;
        if (v) {
            for (unsigned char c : v->name()) {
                if (std::isalnum(c) || c == '_') base.push_back(static_cast<char>(c));
            }
        }
        if (base.empty() || !std::isalpha(static_cast<unsigned char>(base[0]))) {
            base = "V" + base;
        } else {
            base[0] = static_cast<char>(std::toupper(static_cast<unsigned char>(base[0])));
        }
        if (base.size() > 24) base.resize(24);
        std::string cand = base;
        while (used_var_names_.count(cand)) {
            cand = base + "_" + std::to_string(var_ctr_++);
        }
        used_var_names_.insert(cand);
        return cand;
    }

    std::string lookup_var(const TermVariable* v) {
        if (auto it = var_map_.find(v); it != var_map_.end()) return it->second;
        std::string name = assign_var(v);
        var_map_[v] = name;
        return name;
    }

    std::string print_formula(const Term* t, int depth) {
        if (!t) return "$true";
        t = unwrap_annot(const_cast<Term*>(t));
        if (!t) return "$true";
        if (depth >= kMaxDepth || budget_ <= 0) return "'smt_formula_truncated'";
        budget_ -= 4;

        switch (t->kind()) {
            case TermKind::Constant:
                return "holds(" + print_term(t, depth + 1) + ")";
            case TermKind::Variable: {
                const TermVariable* tv = t->as_var();
                if (auto it = let_subst_.find(tv); it != let_subst_.end()) {
                    return print_formula(it->second, depth + 1);
                }
                if (auto it = str_subst_.find(tv); it != str_subst_.end()) {
                    return "holds(" + it->second + ")";
                }
                return "holds(" + lookup_var(tv) + ")";
            }
            case TermKind::Annotated:
                return print_formula(t->as_annot()->subterm(), depth + 1);
            case TermKind::Let: {
                const auto* lt = t->as_let();
                std::vector<std::pair<const TermVariable*, std::optional<const Term*>>> saved;
                saved.reserve(lt->variables().size());
                for (size_t i = 0; i < lt->variables().size() && i < lt->values().size(); ++i) {
                    const TermVariable* v = lt->variables()[i];
                    auto it = let_subst_.find(v);
                    saved.emplace_back(v, it == let_subst_.end() ? std::nullopt : std::optional<const Term*>(it->second));
                    let_subst_[v] = lt->values()[i];
                }
                std::string res = print_formula(lt->subterm(), depth + 1);
                for (const auto& [v, old] : saved) {
                    if (old) let_subst_[v] = *old;
                    else let_subst_.erase(v);
                }
                return res;
            }
            case TermKind::Quantified: {
                const auto* q = t->as_quant();
                auto qvars = q->variables();
                if (qvars.empty()) return print_formula(q->subformula(), depth + 1);
                std::vector<std::pair<const TermVariable*, std::optional<std::string>>> saved;
                std::vector<std::string> names;
                saved.reserve(qvars.size());
                names.reserve(qvars.size());
                for (TermVariable* v : qvars) {
                    auto it = var_map_.find(v);
                    saved.emplace_back(v, it == var_map_.end() ? std::nullopt : std::optional<std::string>(it->second));
                    std::string vn = assign_var(v);
                    var_map_[v] = vn;
                    names.push_back(std::move(vn));
                }
                std::string out;
                out.push_back(q->is_forall() ? '!' : '?');
                out.push_back('[');
                for (size_t i = 0; i < names.size(); ++i) {
                    if (i > 0) out.append(", ");
                    out.append(names[i]);
                }
                out.append("]: (");
                out.append(print_formula(q->subformula(), depth + 1));
                out.push_back(')');
                for (const auto& [v, old] : saved) {
                    if (old) var_map_[v] = *old;
                    else var_map_.erase(v);
                }
                return out;
            }
            case TermKind::Match:
                return print_match(t->as_match(), /*as_formula=*/true, depth + 1);
            case TermKind::Lambda:
                return "'smt_lambda'";
            case TermKind::Application: {
                const auto* app = t->as_app();
                const FunctionSymbol* fn = app->function();
                const std::string_view nm = fn->name();
                auto params = app->parameters();

                if (nm == smtlib::TRUE_SYM) return "$true";
                if (nm == smtlib::FALSE_SYM) return "$false";
                if (nm == smtlib::NOT && params.size() == 1) {
                    Term* inner = unwrap_annot(params[0]);
                    if (inner && inner->is_application() &&
                        inner->as_app()->function()->name() == smtlib::EQUALS &&
                        inner->as_app()->num_params() == 2 &&
                        !inner->as_app()->parameters()[0]->sort()->real_sort()->is_bool_sort()) {
                        return "(" + print_term(inner->as_app()->parameters()[0], depth + 1) +
                               " != " + print_term(inner->as_app()->parameters()[1], depth + 1) + ")";
                    }
                    return "~(" + print_formula(params[0], depth + 1) + ")";
                }
                if (nm == smtlib::AND) {
                    if (params.empty()) return "$true";
                    if (params.size() == 1) return print_formula(params[0], depth + 1);
                    std::string out = "(";
                    for (size_t i = 0; i < params.size(); ++i) {
                        if (i > 0) out.append(" & ");
                        out.append(print_formula(params[i], depth + 1));
                    }
                    out.push_back(')');
                    return out;
                }
                if (nm == smtlib::OR) {
                    if (params.empty()) return "$false";
                    if (params.size() == 1) return print_formula(params[0], depth + 1);
                    std::string out = "(";
                    for (size_t i = 0; i < params.size(); ++i) {
                        if (i > 0) out.append(" | ");
                        out.append(print_formula(params[i], depth + 1));
                    }
                    out.push_back(')');
                    return out;
                }
                if (nm == smtlib::IMPLIES && params.size() >= 2) {
                    std::string res = print_formula(params.back(), depth + 1);
                    for (size_t i = params.size() - 1; i > 0; --i) {
                        res = "(" + print_formula(params[i - 1], depth + 1) + " => " + res + ")";
                    }
                    return res;
                }
                if (nm == smtlib::XOR && params.size() == 2) {
                    return "(" + print_formula(params[0], depth + 1) + " <~> " +
                           print_formula(params[1], depth + 1) + ")";
                }
                if (nm == smtlib::ITE && params.size() == 3) {
                    std::string c = print_formula(params[0], depth + 1);
                    std::string a = print_formula(params[1], depth + 1);
                    std::string b = print_formula(params[2], depth + 1);
                    return "((" + c + " => " + a + ") & (~(" + c + ") => " + b + "))";
                }
                if (nm == smtlib::EQUALS && params.size() >= 2) {
                    const bool is_bool = params[0]->sort()->real_sort()->is_bool_sort();
                    std::string out = params.size() > 2 ? "(" : "";
                    for (size_t i = 0; i + 1 < params.size(); ++i) {
                        if (i > 0) out.append(" & ");
                        if (is_bool) {
                            out.append("(" + print_formula(params[i], depth + 1) + " <=> " +
                                       print_formula(params[i + 1], depth + 1) + ")");
                        } else {
                            out.append("(" + print_term(params[i], depth + 1) + " = " +
                                       print_term(params[i + 1], depth + 1) + ")");
                        }
                    }
                    if (params.size() > 2) out.push_back(')');
                    return out;
                }
                if (nm == smtlib::DISTINCT && params.size() >= 2) {
                    const bool is_bool = params[0]->sort()->real_sort()->is_bool_sort();
                    std::vector<std::string> pairs;
                    for (size_t i = 0; i < params.size(); ++i) {
                        for (size_t j = i + 1; j < params.size(); ++j) {
                            if (is_bool) {
                                pairs.push_back("(" + print_formula(params[i], depth + 1) + " <~> " +
                                                print_formula(params[j], depth + 1) + ")");
                            } else {
                                pairs.push_back("(" + print_term(params[i], depth + 1) + " != " +
                                                print_term(params[j], depth + 1) + ")");
                            }
                        }
                    }
                    if (pairs.size() == 1) return pairs[0];
                    std::string out = "(";
                    for (size_t i = 0; i < pairs.size(); ++i) {
                        if (i > 0) out.append(" & ");
                        out.append(pairs[i]);
                    }
                    out.push_back(')');
                    return out;
                }
                if ((nm == smtlib::LT || nm == smtlib::LEQ || nm == smtlib::GT || nm == smtlib::GEQ) &&
                    params.size() >= 2) {
                    std::string_view pred = "$less";
                    if (nm == smtlib::LEQ) pred = "$lesseq";
                    else if (nm == smtlib::GT) pred = "$greater";
                    else if (nm == smtlib::GEQ) pred = "$greatereq";
                    std::string out = params.size() > 2 ? "(" : "";
                    for (size_t i = 0; i + 1 < params.size(); ++i) {
                        if (i > 0) out.append(" & ");
                        out.append(pred);
                        out.push_back('(');
                        out.append(print_term(params[i], depth + 1));
                        out.append(", ");
                        out.append(print_term(params[i + 1], depth + 1));
                        out.push_back(')');
                    }
                    if (params.size() > 2) out.push_back(')');
                    return out;
                }
                if (fn->is_tester() && params.size() == 1) {
                    std::string_view cn = tester_ctor_name_str(fn);
                    std::string pred = tstp_atomic_word(cn.empty() ? std::string(nm) : ("is_" + std::string(cn)));
                    return pred + "(" + print_term(params[0], depth + 1) + ")";
                }
                std::string pname = format_fun_name(fn);
                if (params.empty()) return pname;
                std::string out = pname + "(";
                for (size_t i = 0; i < params.size(); ++i) {
                    if (i > 0) out.append(", ");
                    out.append(print_term(params[i], depth + 1));
                }
                out.push_back(')');
                return out;
            }
        }
        return "$true";
    }

    std::string print_term(const Term* t, int depth) {
        if (!t) return "'smt_nil'";
        t = unwrap_annot(const_cast<Term*>(t));
        if (!t) return "'smt_nil'";
        if (depth >= kMaxDepth || budget_ <= 0) return "'smt_term_truncated'";
        budget_ -= 3;

        switch (t->kind()) {
            case TermKind::Constant: {
                const auto* c = t->as_const();
                if (c->is_numeral()) return c->as_bigint().to_string();
                return tstp_atomic_word(c->to_string_direct());
            }
            case TermKind::Variable: {
                const TermVariable* tv = t->as_var();
                if (auto it = let_subst_.find(tv); it != let_subst_.end()) {
                    return print_term(it->second, depth + 1);
                }
                if (auto it = str_subst_.find(tv); it != str_subst_.end()) {
                    return it->second;
                }
                return lookup_var(tv);
            }
            case TermKind::Annotated:
                return print_term(t->as_annot()->subterm(), depth + 1);
            case TermKind::Let: {
                const auto* lt = t->as_let();
                std::vector<std::pair<const TermVariable*, std::optional<const Term*>>> saved;
                saved.reserve(lt->variables().size());
                for (size_t i = 0; i < lt->variables().size() && i < lt->values().size(); ++i) {
                    const TermVariable* v = lt->variables()[i];
                    auto it = let_subst_.find(v);
                    saved.emplace_back(v, it == let_subst_.end() ? std::nullopt : std::optional<const Term*>(it->second));
                    let_subst_[v] = lt->values()[i];
                }
                std::string res = print_term(lt->subterm(), depth + 1);
                for (const auto& [v, old] : saved) {
                    if (old) let_subst_[v] = *old;
                    else let_subst_.erase(v);
                }
                return res;
            }
            case TermKind::Quantified:
                return "$ite(" + print_formula(t, depth + 1) + ", '$true', '$false')";
            case TermKind::Match:
                return print_match(t->as_match(), /*as_formula=*/false, depth + 1);
            case TermKind::Lambda:
                return "'smt_lambda'";
            case TermKind::Application: {
                const auto* app = t->as_app();
                const FunctionSymbol* fn = app->function();
                const std::string_view nm = fn->name();
                auto params = app->parameters();

                if (nm == smtlib::TRUE_SYM) return "'$true'";
                if (nm == smtlib::FALSE_SYM) return "'$false'";
                if (nm == smtlib::ITE && params.size() == 3) {
                    return "$ite(" + print_formula(params[0], depth + 1) + ", " +
                           print_term(params[1], depth + 1) + ", " +
                           print_term(params[2], depth + 1) + ")";
                }
                if (nm == smtlib::NOT || nm == smtlib::AND || nm == smtlib::OR ||
                    nm == smtlib::IMPLIES || nm == smtlib::XOR || nm == smtlib::EQUALS ||
                    nm == smtlib::DISTINCT || nm == smtlib::LT || nm == smtlib::LEQ ||
                    nm == smtlib::GT || nm == smtlib::GEQ || fn->is_tester()) {
                    return "$ite(" + print_formula(t, depth + 1) + ", '$true', '$false')";
                }
                if (nm == smtlib::PLUS && params.size() >= 2) {
                    std::string acc = print_term(params[0], depth + 1);
                    for (size_t i = 1; i < params.size(); ++i) {
                        acc = "$sum(" + acc + ", " + print_term(params[i], depth + 1) + ")";
                    }
                    return acc;
                }
                if (nm == smtlib::MINUS && params.size() == 1) {
                    Term* inner = unwrap_annot(params[0]);
                    if (inner && inner->is_constant() && inner->as_const()->is_numeral()) {
                        return "-" + inner->as_const()->as_bigint().to_string();
                    }
                    return "$uminus(" + print_term(params[0], depth + 1) + ")";
                }
                if (nm == smtlib::MINUS && params.size() >= 2) {
                    std::string acc = print_term(params[0], depth + 1);
                    for (size_t i = 1; i < params.size(); ++i) {
                        acc = "$difference(" + acc + ", " + print_term(params[i], depth + 1) + ")";
                    }
                    return acc;
                }
                if (nm == smtlib::MUL && params.size() >= 2) {
                    std::string acc = print_term(params[0], depth + 1);
                    for (size_t i = 1; i < params.size(); ++i) {
                        acc = "$product(" + acc + ", " + print_term(params[i], depth + 1) + ")";
                    }
                    return acc;
                }
                if (nm == smtlib::DIV && params.size() == 2) {
                    return "$quotient_e(" + print_term(params[0], depth + 1) + ", " +
                           print_term(params[1], depth + 1) + ")";
                }
                if (nm == smtlib::MOD && params.size() == 2) {
                    return "$remainder_e(" + print_term(params[0], depth + 1) + ", " +
                           print_term(params[1], depth + 1) + ")";
                }
                std::string fname = format_fun_name(fn);
                if (params.empty()) return fname;
                std::string out = fname + "(";
                for (size_t i = 0; i < params.size(); ++i) {
                    if (i > 0) out.append(", ");
                    out.append(print_term(params[i], depth + 1));
                }
                out.push_back(')');
                return out;
            }
        }
        return "'smt_nil'";
    }

    std::string print_match(const MatchTerm* m, bool as_formula, int depth) {
        if (!m || m->cases().empty()) return as_formula ? "$true" : "'smt_match'";
        const std::string dt_str = print_term(m->data_term(), depth + 1);
        const Sort* dt_sort = m->data_term() ? m->data_term()->sort()->real_sort() : nullptr;

        auto print_case_body = [&](const MatchTerm::Case& mc) -> std::string {
            std::vector<std::pair<const TermVariable*, std::optional<std::string>>> saved;
            if (mc.constructor == nullptr) {
                if (mc.vars.size() == 1) {
                    const TermVariable* v = mc.vars[0];
                    auto it = str_subst_.find(v);
                    saved.emplace_back(v, it == str_subst_.end() ? std::nullopt : std::optional<std::string>(it->second));
                    str_subst_[v] = dt_str;
                }
            } else {
                const std::vector<std::string_view>* sel_names = nullptr;
                if (dt_sort && dt_sort->is_datatype_sort()) {
                    for (const auto& c : dt_sort->symbol()->dt_constructors()) {
                        if (c.name == mc.constructor->name()) {
                            sel_names = &c.selectors;
                            break;
                        }
                    }
                }
                for (size_t i = 0; i < mc.vars.size(); ++i) {
                    const TermVariable* v = mc.vars[i];
                    auto it = str_subst_.find(v);
                    saved.emplace_back(v, it == str_subst_.end() ? std::nullopt : std::optional<std::string>(it->second));
                    std::string sel = (sel_names && i < sel_names->size() && !(*sel_names)[i].empty())
                                          ? tstp_atomic_word((*sel_names)[i])
                                          : tstp_atomic_word("sel_" + std::to_string(i));
                    str_subst_[v] = sel + "(" + dt_str + ")";
                }
            }
            std::string body = as_formula ? print_formula(mc.body, depth + 1) : print_term(mc.body, depth + 1);
            for (const auto& [v, old] : saved) {
                if (old) str_subst_[v] = *old;
                else str_subst_.erase(v);
            }
            return body;
        };

        const auto& cases = m->cases();
        std::string acc = print_case_body(cases.back());
        for (size_t ci = cases.size() - 1; ci > 0; --ci) {
            const auto& mc = cases[ci - 1];
            std::string then_s = print_case_body(mc);
            if (!mc.constructor) {
                acc = std::move(then_s);
                continue;
            }
            std::string cond;
            if (mc.constructor->num_params() == 0) {
                cond = "(" + dt_str + " = " + format_fun_name(mc.constructor) + ")";
            } else {
                cond = tstp_atomic_word("is_" + std::string(mc.constructor->name())) + "(" + dt_str + ")";
            }
            if (as_formula) {
                acc = "((" + cond + " => " + then_s + ") & (~(" + cond + ") => " + acc + "))";
            } else {
                acc = "$ite(" + cond + ", " + then_s + ", " + acc + ")";
            }
        }
        return acc;
    }

    static std::string format_fun_name(const FunctionSymbol* fn) {
        if (!fn) return "'sym'";
        if (fn->indices().empty()) return tstp_atomic_word(fn->name());
        std::string full(fn->name());
        for (std::string_view idx : fn->indices()) {
            full.push_back('_');
            full.append(idx);
        }
        return tstp_atomic_word(full);
    }

    std::unordered_map<const TermVariable*, std::string> var_map_;
    std::unordered_set<std::string> used_var_names_;
    std::unordered_map<const TermVariable*, const Term*> let_subst_;
    std::unordered_map<const TermVariable*, std::string> str_subst_;
    uint32_t var_ctr_ = 0;
    int budget_ = 4096;
};

std::string format_term_tstp(const Term* t) {
    TstpTermPrinter p;
    return p.format_formula(t);
}

std::string format_term_smt_line(const Term* t) {
    if (!t) return "true";
    return sanitize_tstp_comment(t->to_string_direct());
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

void InductSolver::finalize_used_assertion_indices(InductOracle& oracle,
                                                   const SubgoalRecord& final_check_rec,
                                                   const ProvedLemma& main_lemma,
                                                   std::span<const ProvedLemma> stage25_lemmas,
                                                   std::span<Term* const> assertions) {
    used_assertion_indices_.clear();
    proof_trace_.clear();
    const size_t total_assertions = assertions.size();

    // Build unified table of proved lemmas: Stage 2.5 helpers [0..M-1], optional main lemma at M.
    std::vector<const ProvedLemma*> all_lemmas;
    all_lemmas.reserve(stage25_lemmas.size() + 1);
    for (const ProvedLemma& pl : stage25_lemmas) all_lemmas.push_back(&pl);
    const bool has_main_lemma = (main_lemma.universal_lemma != nullptr);
    const uint32_t main_lid = static_cast<uint32_t>(all_lemmas.size());
    if (has_main_lemma) all_lemmas.push_back(&main_lemma);

    std::unordered_set<uint32_t> used_in;
    std::unordered_set<uint32_t> visited_lids;
    std::vector<uint32_t> lemma_work;

    // 1. Extract core of the mandatory final black-box refutation check.
    std::unordered_set<uint32_t> final_in_raw;
    std::unordered_set<uint32_t> final_lids_raw;
    oracle.extract_subgoal_core(final_check_rec, final_in_raw, final_lids_raw, /*timeout_ms=*/180);

    for (uint32_t idx : final_in_raw) {
        if (idx < total_assertions) used_in.insert(idx);
    }
    for (uint32_t lid : final_lids_raw) {
        if (lid < all_lemmas.size() && visited_lids.insert(lid).second) {
            lemma_work.push_back(lid);
        }
    }

    // Per-lemma extracted subgoal premises (only populated when proof trace is enabled).
    struct SubgoalExtracted {
        std::vector<uint32_t> in_idxs;
        std::vector<uint32_t> dep_lids;
    };
    std::unordered_map<uint32_t, std::vector<SubgoalExtracted>> lemma_subgoal_cores;

    // 2. Transitively extract cores for every reachable proved lemma's subgoals.
    while (!lemma_work.empty()) {
        const uint32_t lid = lemma_work.back();
        lemma_work.pop_back();
        const ProvedLemma* pl = all_lemmas[lid];
        if (!pl) continue;

        std::vector<SubgoalExtracted> extracted;
        if (cfg_.enable_proof_trace) extracted.reserve(pl->subgoals.size());

        for (const SubgoalRecord& sr : pl->subgoals) {
            std::unordered_set<uint32_t> sr_in;
            std::unordered_set<uint32_t> sr_lids;
            oracle.extract_subgoal_core(sr, sr_in, sr_lids, /*timeout_ms=*/180);

            SubgoalExtracted se;
            for (uint32_t idx : sr_in) {
                if (idx < total_assertions) {
                    used_in.insert(idx);
                    if (cfg_.enable_proof_trace) se.in_idxs.push_back(idx);
                }
            }
            for (uint32_t dep : sr_lids) {
                // Strictly earlier lemma IDs enforce DAG acyclicity by construction.
                if (dep < lid) {
                    if (visited_lids.insert(dep).second) lemma_work.push_back(dep);
                    if (cfg_.enable_proof_trace) se.dep_lids.push_back(dep);
                }
            }
            if (cfg_.enable_proof_trace) {
                std::sort(se.in_idxs.begin(), se.in_idxs.end());
                se.in_idxs.erase(std::unique(se.in_idxs.begin(), se.in_idxs.end()), se.in_idxs.end());
                std::sort(se.dep_lids.begin(), se.dep_lids.end());
                se.dep_lids.erase(std::unique(se.dep_lids.begin(), se.dep_lids.end()), se.dep_lids.end());
                extracted.push_back(std::move(se));
            }
        }
        if (cfg_.enable_proof_trace) {
            lemma_subgoal_cores.emplace(lid, std::move(extracted));
        }
    }

    used_assertion_indices_.reserve(used_in.size());
    for (uint32_t idx : used_in) {
        if (idx < total_assertions) used_assertion_indices_.push_back(idx);
    }
    std::sort(used_assertion_indices_.begin(), used_assertion_indices_.end());
    used_assertion_indices_.erase(
        std::unique(used_assertion_indices_.begin(), used_assertion_indices_.end()),
        used_assertion_indices_.end());

    if (!cfg_.enable_proof_trace) return;

    // 3. Assemble structured, topologically ordered InductProofTrace.
    proof_trace_.input_assertions.reserve(used_assertion_indices_.size());
    for (uint32_t idx : used_assertion_indices_) {
        InductInputAssertionTrace iat;
        iat.input_index = idx;
        iat.smt_formula = format_term_smt_line(assertions[idx]);
        iat.tstp_formula = format_term_tstp(assertions[idx]);
        proof_trace_.input_assertions.push_back(std::move(iat));
    }

    std::vector<uint32_t> ordered_old_lids(visited_lids.begin(), visited_lids.end());
    std::sort(ordered_old_lids.begin(), ordered_old_lids.end());

    std::unordered_map<uint32_t, uint32_t> old_to_new;
    old_to_new.reserve(ordered_old_lids.size() * 2 + 1);
    for (size_t i = 0; i < ordered_old_lids.size(); ++i) {
        old_to_new[ordered_old_lids[i]] = static_cast<uint32_t>(i);
    }

    proof_trace_.lemmas.reserve(ordered_old_lids.size());
    for (size_t i = 0; i < ordered_old_lids.size(); ++i) {
        const uint32_t old_lid = ordered_old_lids[i];
        const ProvedLemma* pl = all_lemmas[old_lid];
        if (!pl || !pl->universal_lemma) continue;

        InductProofStep step;
        step.lemma_id = static_cast<uint32_t>(i);
        step.scheme = pl->scheme;
        step.scheme_target = pl->scheme_target;
        step.smt_formula = format_term_smt_line(pl->universal_lemma);
        step.tstp_formula = format_term_tstp(pl->universal_lemma);
        step.is_helper_lemma = !(has_main_lemma && old_lid == main_lid);

        const auto core_it = lemma_subgoal_cores.find(old_lid);
        step.subgoals.reserve(pl->subgoals.size());
        for (size_t si = 0; si < pl->subgoals.size(); ++si) {
            const SubgoalRecord& sr = pl->subgoals[si];
            InductSubgoalTrace sgt;
            sgt.label = sr.trace_label.empty() ? ("subgoal_" + std::to_string(si)) : sr.trace_label;
            sgt.smt_formula = format_term_smt_line(sr.trace_formula);
            sgt.tstp_formula = sr.trace_formula ? format_term_tstp(sr.trace_formula) : "$true";
            if (core_it != lemma_subgoal_cores.end() && si < core_it->second.size()) {
                sgt.premise_input_indices = core_it->second[si].in_idxs;
                for (uint32_t dep_old : core_it->second[si].dep_lids) {
                    if (auto mit = old_to_new.find(dep_old); mit != old_to_new.end() && mit->second < step.lemma_id) {
                        sgt.premise_lemma_ids.push_back(mit->second);
                    }
                }
                std::sort(sgt.premise_lemma_ids.begin(), sgt.premise_lemma_ids.end());
                sgt.premise_lemma_ids.erase(
                    std::unique(sgt.premise_lemma_ids.begin(), sgt.premise_lemma_ids.end()),
                    sgt.premise_lemma_ids.end());
            }
            step.subgoals.push_back(std::move(sgt));
        }
        proof_trace_.lemmas.push_back(std::move(step));
    }

    for (uint32_t idx : final_in_raw) {
        if (idx < total_assertions) proof_trace_.refutation_input_indices.push_back(idx);
    }
    std::sort(proof_trace_.refutation_input_indices.begin(), proof_trace_.refutation_input_indices.end());
    proof_trace_.refutation_input_indices.erase(
        std::unique(proof_trace_.refutation_input_indices.begin(), proof_trace_.refutation_input_indices.end()),
        proof_trace_.refutation_input_indices.end());

    for (uint32_t old_lid : final_lids_raw) {
        if (auto mit = old_to_new.find(old_lid); mit != old_to_new.end()) {
            proof_trace_.refutation_lemma_ids.push_back(mit->second);
        }
    }
    std::sort(proof_trace_.refutation_lemma_ids.begin(), proof_trace_.refutation_lemma_ids.end());
    proof_trace_.refutation_lemma_ids.erase(
        std::unique(proof_trace_.refutation_lemma_ids.begin(), proof_trace_.refutation_lemma_ids.end()),
        proof_trace_.refutation_lemma_ids.end());

    proof_trace_.valid = true;
}

std::string InductSolver::format_tstp_proof(std::string_view problem_name) const {
    if (!proof_trace_.valid) return {};

    std::ostringstream out;
    const std::string safe_prob = sanitize_tstp_comment(
        problem_name.empty() ? std::string_view("helix_problem") : problem_name, 128);
    out << "% Helix Induction Proof Skeleton for " << safe_prob << "\n";
    out << "% Input assertions: " << proof_trace_.input_assertions.size()
        << ", Proved lemmas: " << proof_trace_.lemmas.size() << "\n";

    // 1. Input assertions (axioms).
    for (const InductInputAssertionTrace& ax : proof_trace_.input_assertions) {
        out << "% ax_" << ax.input_index << " [smt]: " << sanitize_tstp_comment(ax.smt_formula) << "\n";
        out << "fof(ax_" << ax.input_index << ", axiom, " << ax.tstp_formula << ").\n";
    }

    auto emit_premise_list = [&](const std::vector<uint32_t>& in_idxs,
                                 const std::vector<uint32_t>& lem_ids) {
        out << "[";
        bool first = true;
        for (uint32_t idx : in_idxs) {
            if (!first) out << ", ";
            out << "ax_" << idx;
            first = false;
        }
        for (uint32_t lid : lem_ids) {
            if (!first) out << ", ";
            out << "lemma_" << lid;
            first = false;
        }
        out << "]";
    };

    // 2. Proved inductive lemmas (helper lemmas first, then main lemma) and their subgoals.
    for (const InductProofStep& step : proof_trace_.lemmas) {
        std::vector<std::string> subgoal_ids;
        subgoal_ids.reserve(step.subgoals.size());

        for (size_t si = 0; si < step.subgoals.size(); ++si) {
            const InductSubgoalTrace& sg = step.subgoals[si];
            std::string sg_id = "subgoal_" + std::to_string(step.lemma_id) + "_" +
                                std::to_string(si) + "_" + sanitize_tstp_lower_ident(sg.label, "case");
            subgoal_ids.push_back(sg_id);

            out << "% " << sg_id << " [smt]: " << sanitize_tstp_comment(sg.smt_formula) << "\n";
            out << "fof(" << sg_id << ", plain, " << sg.tstp_formula
                << ", inference(smt_oracle, [status(thm)], ";
            emit_premise_list(sg.premise_input_indices, sg.premise_lemma_ids);
            out << ")).\n";
        }

        const std::string_view sch_name = proof_scheme_name(step.scheme);
        out << "% lemma_" << step.lemma_id << (step.is_helper_lemma ? " [helper, " : " [main, ")
            << sch_name;
        if (!step.scheme_target.empty()) {
            out << " on " << sanitize_tstp_comment(step.scheme_target, 64);
        }
        out << "] [smt]: " << sanitize_tstp_comment(step.smt_formula) << "\n";

        out << "fof(lemma_" << step.lemma_id << ", plain, " << step.tstp_formula
            << ", inference(induction, [status(thm), scheme(" << sch_name;
        if (!step.scheme_target.empty()) {
            out << ", " << tstp_atomic_word(step.scheme_target);
        }
        out << ")], [";
        for (size_t si = 0; si < subgoal_ids.size(); ++si) {
            if (si > 0) out << ", ";
            out << subgoal_ids[si];
        }
        out << "])).\n";
    }

    // 3. Final black-box refutation check (`Axioms ∧ ProvedLemmas ∧ NegatedGoal => $false`).
    out << "fof(refutation, plain, $false, inference(smt_refutation, [status(thm)], ";
    emit_premise_list(proof_trace_.refutation_input_indices, proof_trace_.refutation_lemma_ids);
    out << ")).\n";

    return out.str();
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
