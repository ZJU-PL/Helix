#include "fmb/fmb_problem.hpp"

#include "logic/function_symbol.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"

#include <algorithm>
#include <array>
#include <unordered_map>
#include <unordered_set>

namespace helix::fmb {

namespace {

inline Term* unwrap_annot(Term* t) noexcept {
    while (t && t->is_annotated()) t = t->as_annot()->subterm();
    return t;
}

bool is_fmb_sort_supported(const Sort* s) {
    if (!s) return false;
    const Sort* rs = s->real_sort();
    if (rs->is_bool_sort()) return true;
    if (rs->is_numeric_sort() || rs->is_array_sort() || rs->is_bitvec_sort() ||
        rs->is_fp_sort() || rs->is_rm_sort() || rs->is_finite_field_sort() ||
        rs->is_string_sort() || rs->is_reglan_sort() || rs->is_datatype_sort()) {
        return false;
    }
    return !rs->is_internal();
}

struct RawTerm {
    bool is_var = false;
    VarId var_id = 0;
    FunId fun_id = 0;
    SortId sort = 0;
    std::vector<RawTerm> args;
};

struct RawLit {
    enum class Kind : uint8_t { Eq, Pred };
    Kind kind = Kind::Eq;
    bool positive = true;
    PredId pred_id = 0;
    SortId eq_sort = 0;
    RawTerm lhs;
    RawTerm rhs;
    std::vector<RawTerm> args;
};

struct RawClause {
    std::vector<SortId> var_sorts;
    std::vector<RawLit> lits;
};

void collect_raw_term_vars(const RawTerm& rt, std::vector<VarId>& out) {
    if (rt.is_var) {
        if (std::find(out.begin(), out.end(), rt.var_id) == out.end()) out.push_back(rt.var_id);
        return;
    }
    for (const RawTerm& a : rt.args) collect_raw_term_vars(a, out);
}

bool raw_term_occurs_var(const RawTerm& rt, VarId v) noexcept {
    if (rt.is_var) return rt.var_id == v;
    for (const RawTerm& a : rt.args) {
        if (raw_term_occurs_var(a, v)) return true;
    }
    return false;
}

void raw_term_subst(RawTerm& rt, VarId v, const RawTerm& repl) {
    if (rt.is_var) {
        if (rt.var_id == v) rt = repl;
        return;
    }
    for (RawTerm& a : rt.args) {
        raw_term_subst(a, v, repl);
    }
}

void apply_der_raw_clause(RawClause& rc) {
    bool changed = true;
    uint32_t iters = 0;
    while (changed && iters < 32) {
        changed = false;
        ++iters;
        for (size_t i = 0; i < rc.lits.size(); ++i) {
            const RawLit& l = rc.lits[i];
            if (l.kind != RawLit::Kind::Eq || l.positive) continue;
            if (l.lhs.is_var && l.rhs.is_var && l.lhs.var_id == l.rhs.var_id) {
                rc.lits.erase(rc.lits.begin() + static_cast<std::ptrdiff_t>(i));
                changed = true;
                break;
            }
            VarId elim_v = 0;
            RawTerm repl;
            bool can_elim = false;
            if (l.lhs.is_var && !raw_term_occurs_var(l.rhs, l.lhs.var_id)) {
                elim_v = l.lhs.var_id;
                repl = l.rhs;
                can_elim = true;
            } else if (l.rhs.is_var && !raw_term_occurs_var(l.lhs, l.rhs.var_id)) {
                elim_v = l.rhs.var_id;
                repl = l.lhs;
                can_elim = true;
            }
            if (can_elim) {
                rc.lits.erase(rc.lits.begin() + static_cast<std::ptrdiff_t>(i));
                for (RawLit& ol : rc.lits) {
                    if (ol.kind == RawLit::Kind::Eq) {
                        raw_term_subst(ol.lhs, elim_v, repl);
                        raw_term_subst(ol.rhs, elim_v, repl);
                    } else {
                        for (RawTerm& a : ol.args) raw_term_subst(a, elim_v, repl);
                    }
                }
                changed = true;
                break;
            }
        }
    }
}

class FmbBuilder {
public:
    FmbBuilder(Theory& th, FmbProblem& prob) : th_(th), prob_(prob) {}

    bool run(std::span<Term* const> assertions) {
        // 1. Expand user `define-fun` & `let`, strip annotations, and check eligibility.
        std::vector<Term*> clean;
        clean.reserve(assertions.size());
        for (Term* a : assertions) {
            if (!a) continue;
            Term* t = expand_definitions(th_, formula_unlet(strip_annotations(a)));
            if (!t || !check_eligible(t)) return false;
            clean.push_back(t);
        }

        // Register all declared uninterpreted sorts & functions so exported models are total.
        for (const auto& entry : th_.declared_sorts()) {
            SortSymbol* ss = entry.value;
            if (!ss || ss->is_internal() || ss->is_defined() || ss->is_datatype() ||
                ss->num_params() != 0) {
                continue;
            }
            Sort* s = th_.get_sort(ss->name());
            if (is_fmb_sort_supported(s) && !s->real_sort()->is_bool_sort()) {
                get_or_add_sort(s, /*as_arg_sort=*/false);
            }
        }
        for (FunctionSymbol* fn : th_.all_declared_funs_order()) {
            if (!fn || !fn->is_uninterpreted() || fn->is_defined() ||
                fn->is_constructor() || fn->is_selector() || fn->is_tester() ||
                fn->is_model_value()) {
                continue;
            }
            bool ok = is_fmb_sort_supported(fn->return_sort());
            for (Sort* ps : fn->param_sorts()) {
                if (!is_fmb_sort_supported(ps)) ok = false;
            }
            if (!ok) continue;
            if (fn->return_sort()->real_sort()->is_bool_sort()) {
                get_or_add_pred(fn);
            } else {
                get_or_add_fun(fn);
            }
        }

        if (prob_.sorts.empty()) {
            return false;
        }

        // 2. Clausify each assertion into raw FO clauses (NNF + minimal-arity Skolemization + CNF).
        for (Term* a : clean) {
            std::vector<VarId> univ_vars;
            std::vector<SortId> univ_sorts;
            std::unordered_map<TermVariable*, RawTerm> env;
            if (!clausify_top(a, /*pol=*/true, univ_vars, univ_sorts, env, /*split_depth=*/0)) {
                return false;
            }
            if (prob_.trivially_unsat) return true;
        }

        // 2b. Apply Destructive Equality Resolution (DER) on every raw clause before flattening!
        for (RawClause& rc : raw_clauses_) {
            apply_der_raw_clause(rc);
            if (rc.lits.empty()) {
                prob_.trivially_unsat = true;
                return true;
            }
        }

        // 2b2. Unit ground constant-equality propagation (`c1 = c2`):
        // Substitute redundant constant `c2 -> rep(c2)` in all OTHER clauses while retaining the
        // unit equality `c2 = rep(c2)` so model extraction assigns `c2` identically to `rep(c2)`.
        propagate_ground_const_equalities();
        if (prob_.trivially_unsat) return true;

        // 2c. Global Ground Subterm Naming (CSE): collapse shared/nested compound ground terms
        // into 0-ary Skolem constants + unit flat equations (huge reduction in clause arity!).
        name_ground_subterms();

        // If Bool proxy sort was used, record `false != true` disequality (pinned 0 and 1 in solver).
        if (prob_.bool_proxy_sort != kInvalidSort) {
            prob_.const_diseqs.emplace_back(prob_.bool_false_fun, prob_.bool_true_fun);
        }

        // 3. Extract constant disequality pairs before flattening (for clique lower bounds).
        for (const RawClause& rc : raw_clauses_) {
            if (rc.lits.size() == 1 && rc.lits[0].kind == RawLit::Kind::Eq && !rc.lits[0].positive) {
                const RawTerm& l = rc.lits[0].lhs;
                const RawTerm& r = rc.lits[0].rhs;
                if (!l.is_var && l.args.empty() && !r.is_var && r.args.empty() && l.fun_id != r.fun_id) {
                    prob_.const_diseqs.emplace_back(l.fun_id, r.fun_id);
                }
            }
        }

        // 4. Flatten every raw clause into Vampire FMB normal form + DefinitionIntroduction splitting.
        prob_.clauses.reserve(raw_clauses_.size());
        for (const RawClause& rc : raw_clauses_) {
            flatten_clause(rc);
        }

        // 5. Mark sorts actually referenced by clauses (unused declared sorts stay trivially size 1!).
        for (const FmbFlatClause& fc : prob_.clauses) {
            for (SortId s : fc.var_sorts) prob_.sorts[s].used_in_clauses = true;
            for (const FmbFlatLit& l : fc.lits) {
                if (l.kind == FmbFlatLit::Kind::EqFun) {
                    prob_.sorts[prob_.funs[l.sym].ret_sort].used_in_clauses = true;
                    for (SortId s : prob_.funs[l.sym].arg_sorts) prob_.sorts[s].used_in_clauses = true;
                } else if (l.kind == FmbFlatLit::Kind::Pred) {
                    for (SortId s : prob_.preds[l.sym].arg_sorts) prob_.sorts[s].used_in_clauses = true;
                }
            }
        }

        prob_.eligible = true;
        return true;
    }

private:
    SortId get_bool_proxy_sort() {
        if (prob_.bool_proxy_sort != kInvalidSort) return prob_.bool_proxy_sort;
        SortId id = static_cast<SortId>(prob_.sorts.size());
        FmbSortInfo info;
        info.orig_sort = th_.bool_sort();
        info.name = "Bool";
        info.fixed_card = 2;
        info.is_bool_proxy = true;
        info.used_in_clauses = true;
        prob_.sorts.push_back(std::move(info));
        prob_.bool_proxy_sort = id;
        prob_.sort_map[th_.bool_sort()->real_sort()] = id;

        // Allocate pinned 0-ary constants: false = 0, true = 1
        prob_.bool_false_fun = static_cast<FunId>(prob_.funs.size());
        {
            FmbFunInfo fi;
            fi.orig_sym = nullptr;
            fi.name = "@fmb_bool_false";
            fi.ret_sort = id;
            fi.is_skolem = true;
            fi.pinned_bool_val = 0;
            prob_.funs.push_back(std::move(fi));
        }
        prob_.bool_true_fun = static_cast<FunId>(prob_.funs.size());
        {
            FmbFunInfo fi;
            fi.orig_sym = nullptr;
            fi.name = "@fmb_bool_true";
            fi.ret_sort = id;
            fi.is_skolem = true;
            fi.pinned_bool_val = 1;
            prob_.funs.push_back(std::move(fi));
        }
        return id;
    }

    SortId get_or_add_sort(Sort* s, bool as_arg_sort = true) {
        Sort* rs = s->real_sort();
        if (rs->is_bool_sort()) {
            return as_arg_sort ? get_bool_proxy_sort() : kInvalidSort;
        }
        if (auto it = prob_.sort_map.find(rs); it != prob_.sort_map.end()) return it->second;
        SortId id = static_cast<SortId>(prob_.sorts.size());
        prob_.sorts.push_back(FmbSortInfo{rs, std::string(rs->name()), 0, false, false});
        prob_.sort_map[rs] = id;
        return id;
    }

    FunId get_or_add_fun(FunctionSymbol* fn) {
        if (auto it = prob_.fun_map.find(fn); it != prob_.fun_map.end()) return it->second;
        FmbFunInfo info;
        info.orig_sym = fn;
        info.name = std::string(fn->name());
        info.ret_sort = get_or_add_sort(fn->return_sort(), true);
        for (Sort* ps : fn->param_sorts()) {
            info.arg_sorts.push_back(get_or_add_sort(ps, true));
        }
        // Compute `id` AFTER `get_or_add_sort` because `get_bool_proxy_sort()` pushes into `prob_.funs`!
        FunId id = static_cast<FunId>(prob_.funs.size());
        prob_.funs.push_back(std::move(info));
        prob_.fun_map[fn] = id;
        return id;
    }

    FunId make_skolem_fun(const std::vector<SortId>& arg_sorts, SortId ret_sort) {
        FunId id = static_cast<FunId>(prob_.funs.size());
        FmbFunInfo info;
        info.orig_sym = nullptr;
        info.name = "@fmb_sk_" + std::to_string(skolem_ctr_++);
        info.arg_sorts = arg_sorts;
        info.ret_sort = ret_sort;
        info.is_skolem = true;
        prob_.funs.push_back(std::move(info));
        return id;
    }

    PredId get_or_add_pred(FunctionSymbol* fn) {
        if (auto it = prob_.pred_map.find(fn); it != prob_.pred_map.end()) return it->second;
        FmbPredInfo info;
        info.orig_sym = fn;
        info.name = std::string(fn->name());
        for (Sort* ps : fn->param_sorts()) {
            info.arg_sorts.push_back(get_or_add_sort(ps, true));
        }
        PredId id = static_cast<PredId>(prob_.preds.size());
        prob_.preds.push_back(std::move(info));
        prob_.pred_map[fn] = id;
        return id;
    }

    PredId make_aux_pred(const std::vector<SortId>& arg_sorts) {
        PredId id = static_cast<PredId>(prob_.preds.size());
        FmbPredInfo info;
        info.orig_sym = nullptr;
        info.name = "@fmb_def_" + std::to_string(aux_pred_ctr_++);
        info.arg_sorts = arg_sorts;
        info.is_aux = true;
        prob_.preds.push_back(std::move(info));
        return id;
    }

    // Collect minimal subset of `univ_vars` that `root` actually depends on under `env`.
    void collect_dep_vars(const Term* root,
                          const std::vector<VarId>& univ_vars,
                          const std::vector<SortId>& univ_sorts,
                          const std::unordered_map<TermVariable*, RawTerm>& env,
                          std::vector<VarId>& out_vars,
                          std::vector<SortId>& out_sorts) const {
        out_vars.clear();
        out_sorts.clear();
        if (univ_vars.empty() || !root) return;

        std::vector<VarId> found;
        std::unordered_set<const Term*> vis;
        std::vector<const Term*> stk{root};
        while (!stk.empty()) {
            const Term* t = stk.back();
            stk.pop_back();
            if (!t || !vis.insert(t).second) continue;
            switch (t->kind()) {
                case TermKind::Variable: {
                    auto it = env.find(const_cast<TermVariable*>(t->as_var()));
                    if (it != env.end()) {
                        collect_raw_term_vars(it->second, found);
                    }
                    break;
                }
                case TermKind::Application:
                    for (Term* p : t->as_app()->parameters()) stk.push_back(p);
                    break;
                case TermKind::Annotated:
                    stk.push_back(t->as_annot()->subterm());
                    break;
                case TermKind::Let:
                    for (Term* v : t->as_let()->values()) stk.push_back(v);
                    stk.push_back(t->as_let()->subterm());
                    break;
                case TermKind::Quantified:
                    stk.push_back(t->as_quant()->subformula());
                    break;
                default:
                    break;
            }
        }
        for (size_t i = 0; i < univ_vars.size(); ++i) {
            if (std::find(found.begin(), found.end(), univ_vars[i]) != found.end()) {
                out_vars.push_back(univ_vars[i]);
                out_sorts.push_back(univ_sorts[i]);
            }
        }
    }

    Term* binarize_implies(const ApplicationTerm* app) {
        const size_t n = app->num_params();
        Term* cur = app->parameters()[n - 1];
        for (size_t i = n - 1; i > 0; --i) {
            cur = th_.mk_implies(app->parameters()[i - 1], cur);
        }
        return cur;
    }

    Term* binarize_eq_chain(const ApplicationTerm* app) {
        std::vector<Term*> conj;
        conj.reserve(app->num_params() - 1);
        for (size_t i = 0; i + 1 < app->num_params(); ++i) {
            conj.push_back(th_.mk_eq(app->parameters()[i], app->parameters()[i + 1]));
        }
        return th_.mk_and(conj);
    }

    Term* binarize_xor(const ApplicationTerm* app) {
        Term* cur = app->parameters()[0];
        for (size_t i = 1; i < app->num_params(); ++i) {
            cur = th_.term(smtlib::XOR, std::array<Term*, 2>{cur, app->parameters()[i]});
        }
        return cur;
    }

    bool check_eligible(const Term* root) {
        std::unordered_set<const Term*> vis;
        std::vector<const Term*> stk{root};
        while (!stk.empty()) {
            const Term* t = stk.back();
            stk.pop_back();
            if (!t || !vis.insert(t).second) continue;
            if (!is_fmb_sort_supported(t->sort())) return false;
            switch (t->kind()) {
                case TermKind::Constant:
                case TermKind::Lambda:
                case TermKind::Match:
                    return false;
                case TermKind::Variable:
                    break;
                case TermKind::Annotated:
                    stk.push_back(t->as_annot()->subterm());
                    break;
                case TermKind::Let:
                    for (Term* v : t->as_let()->values()) stk.push_back(v);
                    stk.push_back(t->as_let()->subterm());
                    break;
                case TermKind::Quantified: {
                    const auto* q = t->as_quant();
                    for (TermVariable* v : q->variables()) {
                        if (!is_fmb_sort_supported(v->sort())) return false;
                    }
                    stk.push_back(q->subformula());
                    break;
                }
                case TermKind::Application: {
                    const auto* app = t->as_app();
                    const FunctionSymbol* fn = app->function();
                    const std::string_view nm = fn->name();
                    if (fn->is_intern()) {
                        if (nm == "true" || nm == "false" || nm == smtlib::NOT ||
                            nm == smtlib::AND || nm == smtlib::OR || nm == smtlib::IMPLIES ||
                            nm == smtlib::XOR || nm == smtlib::EQUALS || nm == smtlib::DISTINCT ||
                            nm == smtlib::ITE) {
                            // Supported (including term-level ITE!)
                        } else {
                            return false;
                        }
                    }
                    for (Term* p : app->parameters()) stk.push_back(p);
                    break;
                }
            }
        }
        return true;
    }

    bool translate_term(Term* t,
                        std::vector<VarId>& univ_vars,
                        std::vector<SortId>& univ_sorts,
                        std::unordered_map<TermVariable*, RawTerm>& env,
                        RawTerm& out) {
        t = unwrap_annot(t);
        if (!t) return false;

        // Bool-sorted expression in term position (argument to Bool-arg UF): lift to 2-elem Bool proxy!
        if (t->sort()->real_sort()->is_bool_sort()) {
            SortId bs = get_bool_proxy_sort();
            if (t == th_.true_term()) {
                out = RawTerm{false, 0, prob_.bool_true_fun, bs, {}};
                return true;
            }
            if (t == th_.false_term()) {
                out = RawTerm{false, 0, prob_.bool_false_fun, bs, {}};
                return true;
            }
            if (t->is_variable()) {
                auto it = env.find(t->as_var());
                if (it != env.end()) {
                    out = it->second;
                    return true;
                }
                return false;
            }
            std::vector<VarId> dep_v;
            std::vector<SortId> dep_s;
            collect_dep_vars(t, univ_vars, univ_sorts, env, dep_v, dep_s);
            FunId bsk = make_skolem_fun(dep_s, bs);
            RawTerm bterm;
            bterm.is_var = false;
            bterm.fun_id = bsk;
            bterm.sort = bs;
            for (size_t i = 0; i < dep_v.size(); ++i) {
                bterm.args.push_back(RawTerm{true, dep_v[i], 0, dep_s[i], {}});
            }
            RawLit eq_true;
            eq_true.kind = RawLit::Kind::Eq;
            eq_true.positive = true;
            eq_true.eq_sort = bs;
            eq_true.lhs = bterm;
            eq_true.rhs = RawTerm{false, 0, prob_.bool_true_fun, bs, {}};

            RawLit eq_false = eq_true;
            eq_false.rhs = RawTerm{false, 0, prob_.bool_false_fun, bs, {}};

            if (!clausify_guarded(eq_true, t, false, univ_vars, univ_sorts, env, 0)) return false;
            if (!clausify_guarded(eq_false, t, true, univ_vars, univ_sorts, env, 0)) return false;
            out = std::move(bterm);
            return true;
        }

        if (t->is_variable()) {
            auto it = env.find(t->as_var());
            if (it == env.end()) return false;
            out = it->second;
            return true;
        }
        if (t->is_application()) {
            auto* app = t->as_app();
            FunctionSymbol* fn = app->function();
            // Lift term-level `(ite cond then_t else_t)` via minimal-arity Skolem + 2 guarded clauses!
            if (fn->is_intern() && fn->name() == smtlib::ITE && app->num_params() == 3) {
                SortId ret_s = get_or_add_sort(app->sort(), true);
                std::vector<VarId> dep_v;
                std::vector<SortId> dep_s;
                collect_dep_vars(app, univ_vars, univ_sorts, env, dep_v, dep_s);
                FunId ite_sk = make_skolem_fun(dep_s, ret_s);
                RawTerm ite_term;
                ite_term.is_var = false;
                ite_term.fun_id = ite_sk;
                ite_term.sort = ret_s;
                for (size_t i = 0; i < dep_v.size(); ++i) {
                    ite_term.args.push_back(RawTerm{true, dep_v[i], 0, dep_s[i], {}});
                }
                RawTerm t_then, t_else;
                if (!translate_term(app->parameters()[1], univ_vars, univ_sorts, env, t_then)) return false;
                if (!translate_term(app->parameters()[2], univ_vars, univ_sorts, env, t_else)) return false;

                RawLit eq_then;
                eq_then.kind = RawLit::Kind::Eq;
                eq_then.positive = true;
                eq_then.eq_sort = ret_s;
                eq_then.lhs = ite_term;
                eq_then.rhs = std::move(t_then);

                RawLit eq_else;
                eq_else.kind = RawLit::Kind::Eq;
                eq_else.positive = true;
                eq_else.eq_sort = ret_s;
                eq_else.lhs = ite_term;
                eq_else.rhs = std::move(t_else);

                if (!clausify_guarded(eq_then, app->parameters()[0], false, univ_vars, univ_sorts, env, 0))
                    return false;
                if (!clausify_guarded(eq_else, app->parameters()[0], true, univ_vars, univ_sorts, env, 0))
                    return false;
                out = std::move(ite_term);
                return true;
            }
            if (fn->is_intern()) return false;
            out.is_var = false;
            out.fun_id = get_or_add_fun(fn);
            out.sort = get_or_add_sort(app->sort(), true);
            out.args.clear();
            out.args.reserve(app->num_params());
            for (Term* p : app->parameters()) {
                RawTerm arg;
                if (!translate_term(p, univ_vars, univ_sorts, env, arg)) return false;
                out.args.push_back(std::move(arg));
            }
            return true;
        }
        return false;
    }

    bool clausify_top(Term* f, bool pol,
                      std::vector<VarId>& univ_vars,
                      std::vector<SortId>& univ_sorts,
                      std::unordered_map<TermVariable*, RawTerm>& env,
                      uint32_t split_depth) {
        f = unwrap_annot(f);
        if (!f) return false;

        if (f == th_.true_term()) {
            if (!pol) prob_.trivially_unsat = true;
            return true;
        }
        if (f == th_.false_term()) {
            if (pol) prob_.trivially_unsat = true;
            return true;
        }

        if (f->is_application()) {
            auto* app = f->as_app();
            const std::string_view nm = app->function()->name();
            if (nm == smtlib::NOT && app->num_params() == 1) {
                return clausify_top(app->parameters()[0], !pol, univ_vars, univ_sorts, env, split_depth);
            }
            if (pol && nm == smtlib::AND) {
                for (Term* p : app->parameters()) {
                    if (!clausify_top(p, true, univ_vars, univ_sorts, env, split_depth)) return false;
                    if (prob_.trivially_unsat) return true;
                }
                return true;
            }
            if (!pol && nm == smtlib::OR) {
                for (Term* p : app->parameters()) {
                    if (!clausify_top(p, false, univ_vars, univ_sorts, env, split_depth)) return false;
                    if (prob_.trivially_unsat) return true;
                }
                return true;
            }
            if (nm == smtlib::IMPLIES && app->num_params() > 2) {
                return clausify_top(binarize_implies(app), pol, univ_vars, univ_sorts, env, split_depth);
            }
            if (nm == smtlib::IMPLIES && app->num_params() == 2) {
                Term* a = unwrap_annot(app->parameters()[0]);
                Term* b = unwrap_annot(app->parameters()[1]);
                if (b == th_.false_term()) return clausify_top(a, !pol, univ_vars, univ_sorts, env, split_depth);
                if (a == th_.true_term()) return clausify_top(b, pol, univ_vars, univ_sorts, env, split_depth);
                if (a == th_.false_term() || b == th_.true_term()) {
                    if (!pol) prob_.trivially_unsat = true;
                    return true;
                }
                if (!pol) {
                    if (!clausify_top(a, true, univ_vars, univ_sorts, env, split_depth)) return false;
                    if (prob_.trivially_unsat) return true;
                    return clausify_top(b, false, univ_vars, univ_sorts, env, split_depth);
                }
                if (split_depth < 4) {
                    std::vector<Term*> hyps{a};
                    Term* cons = b;
                    while (cons && cons->is_application() &&
                           cons->as_app()->function()->name() == smtlib::IMPLIES &&
                           cons->as_app()->num_params() == 2) {
                        hyps.push_back(unwrap_annot(cons->as_app()->parameters()[0]));
                        cons = unwrap_annot(cons->as_app()->parameters()[1]);
                    }
                    if (cons == th_.true_term()) return true;
                    if (cons == th_.false_term() && hyps.size() == 1) {
                        return clausify_top(hyps[0], false, univ_vars, univ_sorts, env, split_depth);
                    }
                    if (cons && cons->is_application() &&
                        cons->as_app()->function()->name() == smtlib::AND) {
                        Term* h_all = hyps.size() == 1 ? hyps[0] : static_cast<Term*>(th_.mk_and(hyps));
                        for (Term* cp : cons->as_app()->parameters()) {
                            if (!clausify_top(th_.mk_implies(h_all, cp), true, univ_vars, univ_sorts, env, split_depth + 1))
                                return false;
                            if (prob_.trivially_unsat) return true;
                        }
                        return true;
                    }
                    if (hyps.size() == 1 && a->is_application() &&
                        a->as_app()->function()->name() == smtlib::OR &&
                        a->as_app()->num_params() <= 4) {
                        for (Term* ap : a->as_app()->parameters()) {
                            if (!clausify_top(th_.mk_implies(ap, b), true, univ_vars, univ_sorts, env, split_depth + 1))
                                return false;
                            if (prob_.trivially_unsat) return true;
                        }
                        return true;
                    }
                }
            }
            if (nm == smtlib::EQUALS && app->num_params() > 2) {
                return clausify_top(binarize_eq_chain(app), pol, univ_vars, univ_sorts, env, split_depth);
            }
            if (nm == smtlib::XOR && app->num_params() > 2) {
                return clausify_top(binarize_xor(app), pol, univ_vars, univ_sorts, env, split_depth);
            }
            // Simplify `(= A true)` / `(= A false)` and split top-level Bool iff directly!
            if ((nm == smtlib::EQUALS || nm == smtlib::DISTINCT) && app->num_params() == 2 &&
                app->parameters()[0]->sort()->real_sort()->is_bool_sort()) {
                Term* a = unwrap_annot(app->parameters()[0]);
                Term* b = unwrap_annot(app->parameters()[1]);
                const bool want_eq = (nm == smtlib::EQUALS) ? pol : !pol;
                if (a == th_.true_term()) return clausify_top(b, want_eq, univ_vars, univ_sorts, env, split_depth);
                if (b == th_.true_term()) return clausify_top(a, want_eq, univ_vars, univ_sorts, env, split_depth);
                if (a == th_.false_term()) return clausify_top(b, !want_eq, univ_vars, univ_sorts, env, split_depth);
                if (b == th_.false_term()) return clausify_top(a, !want_eq, univ_vars, univ_sorts, env, split_depth);
                if (split_depth < 3) {
                    if (want_eq) {
                        if (!clausify_top(th_.mk_implies(a, b), true, univ_vars, univ_sorts, env, split_depth + 1)) return false;
                        if (prob_.trivially_unsat) return true;
                        return clausify_top(th_.mk_implies(b, a), true, univ_vars, univ_sorts, env, split_depth + 1);
                    } else {
                        if (!clausify_top(th_.mk_or(a, b), true, univ_vars, univ_sorts, env, split_depth + 1)) return false;
                        if (prob_.trivially_unsat) return true;
                        return clausify_top(th_.mk_or(th_.mk_not(a), th_.mk_not(b)), true, univ_vars, univ_sorts, env, split_depth + 1);
                    }
                }
            }
            if (nm == smtlib::XOR && app->num_params() == 2 && split_depth < 3) {
                Term* a = app->parameters()[0];
                Term* b = app->parameters()[1];
                if (pol) {
                    if (!clausify_top(th_.mk_or(a, b), true, univ_vars, univ_sorts, env, split_depth + 1)) return false;
                    if (prob_.trivially_unsat) return true;
                    return clausify_top(th_.mk_or(th_.mk_not(a), th_.mk_not(b)), true, univ_vars, univ_sorts, env, split_depth + 1);
                } else {
                    if (!clausify_top(th_.mk_implies(a, b), true, univ_vars, univ_sorts, env, split_depth + 1)) return false;
                    if (prob_.trivially_unsat) return true;
                    return clausify_top(th_.mk_implies(b, a), true, univ_vars, univ_sorts, env, split_depth + 1);
                }
            }
            if (nm == smtlib::ITE && app->num_params() == 3 && split_depth < 3) {
                Term* c = app->parameters()[0];
                Term* t1 = app->parameters()[1];
                Term* t2 = app->parameters()[2];
                if (pol) {
                    if (!clausify_top(th_.mk_implies(c, t1), true, univ_vars, univ_sorts, env, split_depth + 1)) return false;
                    if (prob_.trivially_unsat) return true;
                    return clausify_top(th_.mk_implies(th_.mk_not(c), t2), true, univ_vars, univ_sorts, env, split_depth + 1);
                } else {
                    if (!clausify_top(th_.mk_implies(c, th_.mk_not(t1)), true, univ_vars, univ_sorts, env, split_depth + 1)) return false;
                    if (prob_.trivially_unsat) return true;
                    return clausify_top(th_.mk_implies(th_.mk_not(c), th_.mk_not(t2)), true, univ_vars, univ_sorts, env, split_depth + 1);
                }
            }
            if (pol && nm == smtlib::DISTINCT && app->num_params() >= 2 &&
                !app->parameters()[0]->sort()->real_sort()->is_bool_sort()) {
                for (size_t i = 0; i < app->num_params(); ++i) {
                    for (size_t j = i + 1; j < app->num_params(); ++j) {
                        Term* eq = th_.mk_eq(app->parameters()[i], app->parameters()[j]);
                        if (!clausify_top(eq, false, univ_vars, univ_sorts, env, split_depth)) return false;
                    }
                }
                return true;
            }
        }

        if (f->is_quantified()) {
            auto* q = f->as_quant();
            const bool is_univ = (q->is_forall() == pol);
            for (size_t vi = 0; vi < q->variables().size(); ++vi) {
                if (q->variables()[vi]->sort()->real_sort()->is_bool_sort()) {
                    TermVariable* bv = q->variables()[vi];
                    std::vector<TermVariable*> rest;
                    for (size_t j = 0; j < q->variables().size(); ++j) {
                        if (j != vi) rest.push_back(q->variables()[j]);
                    }
                    auto make_sub = [&](Term* val) -> Term* {
                        std::unordered_map<TermVariable*, Term*> sm{{bv, val}};
                        Term* sub = substitute_term(th_, q->subformula(), sm);
                        return rest.empty() ? sub : static_cast<Term*>(th_.quantified_formula(q->quantifier(), rest, sub));
                    };
                    Term* expanded = q->is_forall() ? th_.mk_and(make_sub(th_.true_term()), make_sub(th_.false_term()))
                                                    : th_.mk_or(make_sub(th_.true_term()), make_sub(th_.false_term()));
                    return clausify_top(expanded, pol, univ_vars, univ_sorts, env, split_depth);
                }
            }

            if (is_univ) {
                size_t saved_n = univ_vars.size();
                std::vector<std::pair<TermVariable*, std::pair<bool, RawTerm>>> saved_env;
                for (TermVariable* v : q->variables()) {
                    SortId sid = get_or_add_sort(v->sort(), true);
                    VarId vid = static_cast<VarId>(univ_vars.size());
                    univ_vars.push_back(vid);
                    univ_sorts.push_back(sid);
                    RawTerm vt{true, vid, 0, sid, {}};
                    auto it = env.find(v);
                    saved_env.emplace_back(v, it == env.end() ? std::make_pair(false, RawTerm{})
                                                              : std::make_pair(true, it->second));
                    env[v] = vt;
                }
                bool ok = clausify_top(q->subformula(), pol, univ_vars, univ_sorts, env, split_depth);
                univ_vars.resize(saved_n);
                univ_sorts.resize(saved_n);
                for (const auto& [k, prev] : saved_env) {
                    if (prev.first) env[k] = prev.second;
                    else env.erase(k);
                }
                return ok;
            } else {
                // Minimal-arity Skolemization: depend ONLY on free universal variables in `q`!
                std::vector<VarId> dep_v;
                std::vector<SortId> dep_s;
                collect_dep_vars(q, univ_vars, univ_sorts, env, dep_v, dep_s);
                std::vector<std::pair<TermVariable*, std::pair<bool, RawTerm>>> saved_env;
                for (TermVariable* v : q->variables()) {
                    SortId ret_sid = get_or_add_sort(v->sort(), true);
                    FunId sk_id = make_skolem_fun(dep_s, ret_sid);
                    RawTerm sk_term;
                    sk_term.is_var = false;
                    sk_term.fun_id = sk_id;
                    sk_term.sort = ret_sid;
                    for (size_t i = 0; i < dep_v.size(); ++i) {
                        sk_term.args.push_back(RawTerm{true, dep_v[i], 0, dep_s[i], {}});
                    }
                    auto it = env.find(v);
                    saved_env.emplace_back(v, it == env.end() ? std::make_pair(false, RawTerm{})
                                                              : std::make_pair(true, it->second));
                    env[v] = std::move(sk_term);
                }
                bool ok = clausify_top(q->subformula(), pol, univ_vars, univ_sorts, env, split_depth);
                for (const auto& [k, prev] : saved_env) {
                    if (prev.first) env[k] = prev.second;
                    else env.erase(k);
                }
                return ok;
            }
        }

        RawClause cl;
        cl.var_sorts = univ_sorts;
        bool taut = false;
        if (!collect_disj(f, pol, cl, univ_vars, univ_sorts, env, taut)) return false;
        if (!taut) {
            if (cl.lits.empty()) {
                prob_.trivially_unsat = true;
                return true;
            }
            raw_clauses_.push_back(std::move(cl));
        }
        return true;
    }

    bool introduce_tseitin_lit(Term* f, bool pol,
                               RawClause& out_cl,
                               std::vector<VarId>& univ_vars,
                               std::vector<SortId>& univ_sorts,
                               std::unordered_map<TermVariable*, RawTerm>& env) {
        std::vector<VarId> dep_v;
        std::vector<SortId> dep_s;
        collect_dep_vars(f, univ_vars, univ_sorts, env, dep_v, dep_s);
        PredId pid = make_aux_pred(dep_s);
        RawLit pos_lit;
        pos_lit.kind = RawLit::Kind::Pred;
        pos_lit.positive = true;
        pos_lit.pred_id = pid;
        for (size_t i = 0; i < dep_v.size(); ++i) {
            pos_lit.args.push_back(RawTerm{true, dep_v[i], 0, dep_s[i], {}});
        }
        out_cl.lits.push_back(pos_lit);

        RawLit neg_lit = pos_lit;
        neg_lit.positive = false;
        return clausify_guarded(neg_lit, f, pol, univ_vars, univ_sorts, env, /*split_depth=*/0);
    }

    bool clausify_guarded(const RawLit& guard_lit,
                          Term* f, bool pol,
                          std::vector<VarId>& univ_vars,
                          std::vector<SortId>& univ_sorts,
                          std::unordered_map<TermVariable*, RawTerm>& env,
                          uint32_t split_depth) {
        f = unwrap_annot(f);
        if (!f) return false;
        if (f == th_.true_term()) {
            if (!pol) {
                RawClause cl;
                cl.var_sorts = univ_sorts;
                cl.lits.push_back(guard_lit);
                raw_clauses_.push_back(std::move(cl));
            }
            return true;
        }
        if (f == th_.false_term()) {
            if (pol) {
                RawClause cl;
                cl.var_sorts = univ_sorts;
                cl.lits.push_back(guard_lit);
                raw_clauses_.push_back(std::move(cl));
            }
            return true;
        }
        if (f->is_application()) {
            auto* app = f->as_app();
            const std::string_view nm = app->function()->name();
            if (nm == smtlib::NOT && app->num_params() == 1) {
                return clausify_guarded(guard_lit, app->parameters()[0], !pol, univ_vars, univ_sorts, env, split_depth);
            }
            if (pol && nm == smtlib::AND) {
                for (Term* p : app->parameters()) {
                    if (!clausify_guarded(guard_lit, p, true, univ_vars, univ_sorts, env, split_depth)) return false;
                }
                return true;
            }
            if (!pol && nm == smtlib::OR) {
                for (Term* p : app->parameters()) {
                    if (!clausify_guarded(guard_lit, p, false, univ_vars, univ_sorts, env, split_depth)) return false;
                }
                return true;
            }
            if (nm == smtlib::IMPLIES && app->num_params() > 2) {
                return clausify_guarded(guard_lit, binarize_implies(app), pol, univ_vars, univ_sorts, env, split_depth);
            }
            if (nm == smtlib::IMPLIES && app->num_params() == 2) {
                Term* a = unwrap_annot(app->parameters()[0]);
                Term* b = unwrap_annot(app->parameters()[1]);
                if (b == th_.false_term()) return clausify_guarded(guard_lit, a, !pol, univ_vars, univ_sorts, env, split_depth);
                if (a == th_.true_term()) return clausify_guarded(guard_lit, b, pol, univ_vars, univ_sorts, env, split_depth);
                if (a == th_.false_term() || b == th_.true_term()) {
                    if (!pol) {
                        RawClause cl;
                        cl.var_sorts = univ_sorts;
                        cl.lits.push_back(guard_lit);
                        raw_clauses_.push_back(std::move(cl));
                    }
                    return true;
                }
                if (!pol) {
                    if (!clausify_guarded(guard_lit, a, true, univ_vars, univ_sorts, env, split_depth)) return false;
                    return clausify_guarded(guard_lit, b, false, univ_vars, univ_sorts, env, split_depth);
                }
                if (split_depth < 2 && b->is_application() && b->as_app()->function()->name() == smtlib::AND) {
                    for (Term* bp : b->as_app()->parameters()) {
                        if (!clausify_guarded(guard_lit, th_.mk_implies(a, bp), true, univ_vars, univ_sorts, env, split_depth + 1))
                            return false;
                    }
                    return true;
                }
            }
            if (nm == smtlib::EQUALS && app->num_params() > 2) {
                return clausify_guarded(guard_lit, binarize_eq_chain(app), pol, univ_vars, univ_sorts, env, split_depth);
            }
            if (nm == smtlib::XOR && app->num_params() > 2) {
                return clausify_guarded(guard_lit, binarize_xor(app), pol, univ_vars, univ_sorts, env, split_depth);
            }
            if ((nm == smtlib::EQUALS || nm == smtlib::DISTINCT) && app->num_params() == 2 &&
                app->parameters()[0]->sort()->real_sort()->is_bool_sort()) {
                Term* a = unwrap_annot(app->parameters()[0]);
                Term* b = unwrap_annot(app->parameters()[1]);
                const bool want_eq = (nm == smtlib::EQUALS) ? pol : !pol;
                if (a == th_.true_term()) return clausify_guarded(guard_lit, b, want_eq, univ_vars, univ_sorts, env, split_depth);
                if (b == th_.true_term()) return clausify_guarded(guard_lit, a, want_eq, univ_vars, univ_sorts, env, split_depth);
                if (a == th_.false_term()) return clausify_guarded(guard_lit, b, !want_eq, univ_vars, univ_sorts, env, split_depth);
                if (b == th_.false_term()) return clausify_guarded(guard_lit, a, !want_eq, univ_vars, univ_sorts, env, split_depth);
                if (split_depth < 2) {
                    if (want_eq) {
                        if (!clausify_guarded(guard_lit, th_.mk_implies(a, b), true, univ_vars, univ_sorts, env, split_depth + 1)) return false;
                        return clausify_guarded(guard_lit, th_.mk_implies(b, a), true, univ_vars, univ_sorts, env, split_depth + 1);
                    } else {
                        if (!clausify_guarded(guard_lit, th_.mk_or(a, b), true, univ_vars, univ_sorts, env, split_depth + 1)) return false;
                        return clausify_guarded(guard_lit, th_.mk_or(th_.mk_not(a), th_.mk_not(b)), true, univ_vars, univ_sorts, env, split_depth + 1);
                    }
                }
            }
            if (nm == smtlib::ITE && app->num_params() == 3 && split_depth < 2) {
                Term* c = app->parameters()[0];
                Term* t1 = app->parameters()[1];
                Term* t2 = app->parameters()[2];
                if (pol) {
                    if (!clausify_guarded(guard_lit, th_.mk_implies(c, t1), true, univ_vars, univ_sorts, env, split_depth + 1)) return false;
                    return clausify_guarded(guard_lit, th_.mk_implies(th_.mk_not(c), t2), true, univ_vars, univ_sorts, env, split_depth + 1);
                } else {
                    if (!clausify_guarded(guard_lit, th_.mk_implies(c, th_.mk_not(t1)), true, univ_vars, univ_sorts, env, split_depth + 1)) return false;
                    return clausify_guarded(guard_lit, th_.mk_implies(th_.mk_not(c), th_.mk_not(t2)), true, univ_vars, univ_sorts, env, split_depth + 1);
                }
            }
        }
        if (f->is_quantified()) {
            auto* q = f->as_quant();
            const bool is_univ = (q->is_forall() == pol);
            for (size_t vi = 0; vi < q->variables().size(); ++vi) {
                if (q->variables()[vi]->sort()->real_sort()->is_bool_sort()) {
                    TermVariable* bv = q->variables()[vi];
                    std::vector<TermVariable*> rest;
                    for (size_t j = 0; j < q->variables().size(); ++j) {
                        if (j != vi) rest.push_back(q->variables()[j]);
                    }
                    auto make_sub = [&](Term* val) -> Term* {
                        std::unordered_map<TermVariable*, Term*> sm{{bv, val}};
                        Term* sub = substitute_term(th_, q->subformula(), sm);
                        return rest.empty() ? sub : static_cast<Term*>(th_.quantified_formula(q->quantifier(), rest, sub));
                    };
                    Term* expanded = q->is_forall() ? th_.mk_and(make_sub(th_.true_term()), make_sub(th_.false_term()))
                                                    : th_.mk_or(make_sub(th_.true_term()), make_sub(th_.false_term()));
                    return clausify_guarded(guard_lit, expanded, pol, univ_vars, univ_sorts, env, split_depth);
                }
            }
            if (is_univ) {
                size_t saved_n = univ_vars.size();
                std::vector<std::pair<TermVariable*, std::pair<bool, RawTerm>>> saved_env;
                for (TermVariable* v : q->variables()) {
                    SortId sid = get_or_add_sort(v->sort(), true);
                    VarId vid = static_cast<VarId>(univ_vars.size());
                    univ_vars.push_back(vid);
                    univ_sorts.push_back(sid);
                    RawTerm vt{true, vid, 0, sid, {}};
                    auto it = env.find(v);
                    saved_env.emplace_back(v, it == env.end() ? std::make_pair(false, RawTerm{})
                                                              : std::make_pair(true, it->second));
                    env[v] = vt;
                }
                bool ok = clausify_guarded(guard_lit, q->subformula(), pol, univ_vars, univ_sorts, env, split_depth);
                univ_vars.resize(saved_n);
                univ_sorts.resize(saved_n);
                for (const auto& [k, prev] : saved_env) {
                    if (prev.first) env[k] = prev.second;
                    else env.erase(k);
                }
                return ok;
            } else {
                std::vector<VarId> dep_v;
                std::vector<SortId> dep_s;
                collect_dep_vars(q, univ_vars, univ_sorts, env, dep_v, dep_s);
                std::vector<std::pair<TermVariable*, std::pair<bool, RawTerm>>> saved_env;
                for (TermVariable* v : q->variables()) {
                    SortId ret_sid = get_or_add_sort(v->sort(), true);
                    FunId sk_id = make_skolem_fun(dep_s, ret_sid);
                    RawTerm sk_term;
                    sk_term.is_var = false;
                    sk_term.fun_id = sk_id;
                    sk_term.sort = ret_sid;
                    for (size_t i = 0; i < dep_v.size(); ++i) {
                        sk_term.args.push_back(RawTerm{true, dep_v[i], 0, dep_s[i], {}});
                    }
                    auto it = env.find(v);
                    saved_env.emplace_back(v, it == env.end() ? std::make_pair(false, RawTerm{})
                                                              : std::make_pair(true, it->second));
                    env[v] = std::move(sk_term);
                }
                bool ok = clausify_guarded(guard_lit, q->subformula(), pol, univ_vars, univ_sorts, env, split_depth);
                for (const auto& [k, prev] : saved_env) {
                    if (prev.first) env[k] = prev.second;
                    else env.erase(k);
                }
                return ok;
            }
        }

        RawClause cl;
        cl.var_sorts = univ_sorts;
        cl.lits.push_back(guard_lit);
        bool taut = false;
        if (!collect_disj(f, pol, cl, univ_vars, univ_sorts, env, taut)) return false;
        if (!taut) raw_clauses_.push_back(std::move(cl));
        return true;
    }

    bool collect_disj(Term* f, bool pol,
                      RawClause& cl,
                      std::vector<VarId>& univ_vars,
                      std::vector<SortId>& univ_sorts,
                      std::unordered_map<TermVariable*, RawTerm>& env,
                      bool& taut) {
        f = unwrap_annot(f);
        if (!f) return false;
        if (f == th_.true_term()) {
            if (pol) taut = true;
            return true;
        }
        if (f == th_.false_term()) {
            if (!pol) taut = true;
            return true;
        }
        if (f->is_application()) {
            auto* app = f->as_app();
            const std::string_view nm = app->function()->name();
            if (nm == smtlib::NOT && app->num_params() == 1) {
                return collect_disj(app->parameters()[0], !pol, cl, univ_vars, univ_sorts, env, taut);
            }
            if (pol && nm == smtlib::OR) {
                for (Term* p : app->parameters()) {
                    if (!collect_disj(p, true, cl, univ_vars, univ_sorts, env, taut)) return false;
                    if (taut) return true;
                }
                return true;
            }
            if (!pol && nm == smtlib::AND) {
                for (Term* p : app->parameters()) {
                    if (!collect_disj(p, false, cl, univ_vars, univ_sorts, env, taut)) return false;
                    if (taut) return true;
                }
                return true;
            }
            if (nm == smtlib::IMPLIES && app->num_params() > 2) {
                return collect_disj(binarize_implies(app), pol, cl, univ_vars, univ_sorts, env, taut);
            }
            if (nm == smtlib::IMPLIES && app->num_params() == 2) {
                Term* a = unwrap_annot(app->parameters()[0]);
                Term* b = unwrap_annot(app->parameters()[1]);
                if (b == th_.false_term()) {
                    return collect_disj(a, !pol, cl, univ_vars, univ_sorts, env, taut);
                }
                if (a == th_.true_term()) {
                    return collect_disj(b, pol, cl, univ_vars, univ_sorts, env, taut);
                }
                if (a == th_.false_term() || b == th_.true_term()) {
                    if (pol) taut = true;
                    return true;
                }
                if (pol) {
                    if (!collect_disj(a, false, cl, univ_vars, univ_sorts, env, taut)) return false;
                    if (taut) return true;
                    return collect_disj(b, true, cl, univ_vars, univ_sorts, env, taut);
                }
                return introduce_tseitin_lit(f, pol, cl, univ_vars, univ_sorts, env);
            }
            if (nm == smtlib::EQUALS && app->num_params() > 2) {
                return collect_disj(binarize_eq_chain(app), pol, cl, univ_vars, univ_sorts, env, taut);
            }
            if (nm == smtlib::XOR && app->num_params() > 2) {
                return collect_disj(binarize_xor(app), pol, cl, univ_vars, univ_sorts, env, taut);
            }
            if ((nm == smtlib::EQUALS || nm == smtlib::DISTINCT) && app->num_params() == 2) {
                if (app->parameters()[0]->sort()->real_sort()->is_bool_sort()) {
                    Term* a = unwrap_annot(app->parameters()[0]);
                    Term* b = unwrap_annot(app->parameters()[1]);
                    const bool want_eq = (nm == smtlib::EQUALS) ? pol : !pol;
                    if (a == th_.true_term()) return collect_disj(b, want_eq, cl, univ_vars, univ_sorts, env, taut);
                    if (b == th_.true_term()) return collect_disj(a, want_eq, cl, univ_vars, univ_sorts, env, taut);
                    if (a == th_.false_term()) return collect_disj(b, !want_eq, cl, univ_vars, univ_sorts, env, taut);
                    if (b == th_.false_term()) return collect_disj(a, !want_eq, cl, univ_vars, univ_sorts, env, taut);
                    Term* expanded = want_eq
                                         ? th_.mk_and(th_.mk_implies(a, b), th_.mk_implies(b, a))
                                         : th_.mk_and(th_.mk_or(a, b), th_.mk_or(th_.mk_not(a), th_.mk_not(b)));
                    return introduce_tseitin_lit(expanded, true, cl, univ_vars, univ_sorts, env);
                }
                RawLit lit;
                lit.kind = RawLit::Kind::Eq;
                lit.positive = (nm == smtlib::EQUALS) ? pol : !pol;
                lit.eq_sort = get_or_add_sort(app->parameters()[0]->sort(), true);
                if (!translate_term(app->parameters()[0], univ_vars, univ_sorts, env, lit.lhs)) return false;
                if (!translate_term(app->parameters()[1], univ_vars, univ_sorts, env, lit.rhs)) return false;
                cl.lits.push_back(std::move(lit));
                return true;
            }
            if (nm == smtlib::DISTINCT && app->num_params() > 2) {
                if (app->parameters()[0]->sort()->real_sort()->is_bool_sort()) {
                    if (!pol) taut = true;
                    return true;
                }
                if (!pol) {
                    for (size_t i = 0; i < app->num_params(); ++i) {
                        for (size_t j = i + 1; j < app->num_params(); ++j) {
                            RawLit lit;
                            lit.kind = RawLit::Kind::Eq;
                            lit.positive = true;
                            lit.eq_sort = get_or_add_sort(app->parameters()[i]->sort(), true);
                            if (!translate_term(app->parameters()[i], univ_vars, univ_sorts, env, lit.lhs)) return false;
                            if (!translate_term(app->parameters()[j], univ_vars, univ_sorts, env, lit.rhs)) return false;
                            cl.lits.push_back(std::move(lit));
                        }
                    }
                    return true;
                }
                std::vector<Term*> pairs;
                for (size_t i = 0; i < app->num_params(); ++i) {
                    for (size_t j = i + 1; j < app->num_params(); ++j) {
                        pairs.push_back(th_.mk_not(th_.mk_eq(app->parameters()[i], app->parameters()[j])));
                    }
                }
                return introduce_tseitin_lit(th_.mk_and(pairs), true, cl, univ_vars, univ_sorts, env);
            }
            if (nm == smtlib::XOR && app->num_params() == 2) {
                Term* a = app->parameters()[0];
                Term* b = app->parameters()[1];
                Term* expanded = pol ? th_.mk_and(th_.mk_or(a, b), th_.mk_or(th_.mk_not(a), th_.mk_not(b)))
                                     : th_.mk_and(th_.mk_implies(a, b), th_.mk_implies(b, a));
                return introduce_tseitin_lit(expanded, true, cl, univ_vars, univ_sorts, env);
            }
            if (nm == smtlib::ITE && app->num_params() == 3) {
                Term* c = app->parameters()[0];
                Term* t1 = app->parameters()[1];
                Term* t2 = app->parameters()[2];
                Term* expanded = th_.mk_and(th_.mk_implies(c, t1), th_.mk_implies(th_.mk_not(c), t2));
                return introduce_tseitin_lit(expanded, pol, cl, univ_vars, univ_sorts, env);
            }
            if (nm == smtlib::AND || nm == smtlib::OR || nm == smtlib::IMPLIES) {
                return introduce_tseitin_lit(f, pol, cl, univ_vars, univ_sorts, env);
            }
            if (!app->function()->is_intern()) {
                RawLit lit;
                lit.kind = RawLit::Kind::Pred;
                lit.positive = pol;
                lit.pred_id = get_or_add_pred(app->function());
                lit.args.reserve(app->num_params());
                for (Term* p : app->parameters()) {
                    RawTerm arg;
                    if (!translate_term(p, univ_vars, univ_sorts, env, arg)) return false;
                    lit.args.push_back(std::move(arg));
                }
                cl.lits.push_back(std::move(lit));
                return true;
            }
            return false;
        }
        if (f->is_quantified()) {
            return introduce_tseitin_lit(f, pol, cl, univ_vars, univ_sorts, env);
        }
        return false;
    }

    void propagate_ground_const_equalities() {
        std::unordered_map<FunId, FunId> uf;
        auto find_rep = [&](FunId x) {
            FunId r = x;
            while (true) {
                auto it = uf.find(r);
                if (it == uf.end() || it->second == r) break;
                r = it->second;
            }
            FunId cur = x;
            while (cur != r) {
                FunId nxt = uf[cur];
                uf[cur] = r;
                cur = nxt;
            }
            return r;
        };
        auto prefer_a = [&](FunId a, FunId b) {
            const auto& fa = prob_.funs[a];
            const auto& fb = prob_.funs[b];
            if (fa.pinned_bool_val >= 0 && fb.pinned_bool_val < 0) return true;
            if (fb.pinned_bool_val >= 0 && fa.pinned_bool_val < 0) return false;
            if (fa.is_skolem != fb.is_skolem) return !fa.is_skolem && fb.is_skolem;
            return a < b;
        };

        std::vector<uint8_t> is_unit_const_eq(raw_clauses_.size(), 0);
        for (size_t ci = 0; ci < raw_clauses_.size(); ++ci) {
            const RawClause& rc = raw_clauses_[ci];
            if (rc.lits.size() != 1 || rc.lits[0].kind != RawLit::Kind::Eq || !rc.lits[0].positive) {
                continue;
            }
            const RawTerm& l = rc.lits[0].lhs;
            const RawTerm& r = rc.lits[0].rhs;
            if (l.is_var || !l.args.empty() || r.is_var || !r.args.empty() || l.fun_id == r.fun_id) {
                continue;
            }
            FunId a = l.fun_id;
            FunId b = r.fun_id;
            is_unit_const_eq[ci] = 1;
            if (!uf.count(a)) uf[a] = a;
            if (!uf.count(b)) uf[b] = b;
            FunId ra = find_rep(a);
            FunId rb = find_rep(b);
            if (ra != rb) {
                if (prob_.funs[ra].pinned_bool_val >= 0 && prob_.funs[rb].pinned_bool_val >= 0 &&
                    prob_.funs[ra].pinned_bool_val != prob_.funs[rb].pinned_bool_val) {
                    prob_.trivially_unsat = true;
                    return;
                }
                if (prefer_a(ra, rb)) uf[rb] = ra;
                else uf[ra] = rb;
            }
        }

        std::unordered_map<FunId, FunId> rep_map;
        for (const auto& [k, _] : uf) {
            FunId r = find_rep(k);
            if (r != k) rep_map[k] = r;
        }
        if (rep_map.empty()) return;

        auto rewrite_term = [&](auto& self, RawTerm& t) -> void {
            if (t.is_var) return;
            if (t.args.empty()) {
                if (auto it = rep_map.find(t.fun_id); it != rep_map.end()) {
                    t.fun_id = it->second;
                }
                return;
            }
            for (RawTerm& a : t.args) self(self, a);
        };

        for (size_t ci = 0; ci < raw_clauses_.size(); ++ci) {
            if (is_unit_const_eq[ci]) continue; // Keep unit `c1 = c2` intact for model extraction!
            for (RawLit& l : raw_clauses_[ci].lits) {
                if (l.kind == RawLit::Kind::Eq) {
                    rewrite_term(rewrite_term, l.lhs);
                    rewrite_term(rewrite_term, l.rhs);
                } else {
                    for (RawTerm& a : l.args) rewrite_term(rewrite_term, a);
                }
            }
        }
    }

    struct GroundCseKey {
        FunId fun_id = 0;
        std::vector<FunId> args;
        bool operator==(const GroundCseKey& o) const noexcept {
            return fun_id == o.fun_id && args == o.args;
        }
    };
    struct GroundCseKeyHash {
        size_t operator()(const GroundCseKey& k) const noexcept {
            size_t h = std::hash<uint32_t>{}(k.fun_id);
            for (FunId a : k.args) h ^= std::hash<uint32_t>{}(a) + 0x9e3779b9u + (h << 6) + (h >> 2);
            return h;
        }
    };

    void name_ground_subterms() {
        std::unordered_map<GroundCseKey, FunId, GroundCseKeyHash> cse_map;
        std::vector<RawClause> cse_defs;

        auto rewrite = [&](auto& self, RawTerm& t, bool keep_top) -> void {
            if (t.is_var || t.args.empty()) return;
            for (RawTerm& a : t.args) {
                self(self, a, false);
            }
            if (keep_top) return;
            // Check if every child is now a 0-ary constant (i.e. `t` is ground!)
            std::vector<FunId> cargs;
            cargs.reserve(t.args.size());
            for (const RawTerm& a : t.args) {
                if (a.is_var || !a.args.empty()) return;
                cargs.push_back(a.fun_id);
            }
            GroundCseKey key{t.fun_id, cargs};
            auto it = cse_map.find(key);
            FunId gid = kInvalidFun;
            if (it != cse_map.end()) {
                gid = it->second;
            } else {
                gid = make_skolem_fun({}, t.sort);
                cse_map.emplace(std::move(key), gid);
                RawClause def_cl;
                RawLit eq;
                eq.kind = RawLit::Kind::Eq;
                eq.positive = true;
                eq.eq_sort = t.sort;
                eq.lhs = t;
                eq.rhs = RawTerm{false, 0, gid, t.sort, {}};
                def_cl.lits.push_back(std::move(eq));
                cse_defs.push_back(std::move(def_cl));
            }
            t = RawTerm{false, 0, gid, t.sort, {}};
        };

        for (RawClause& rc : raw_clauses_) {
            const bool is_unit_pos_eq =
                (rc.lits.size() == 1 && rc.lits[0].kind == RawLit::Kind::Eq && rc.lits[0].positive);
            for (RawLit& l : rc.lits) {
                if (l.kind == RawLit::Kind::Eq) {
                    const bool lhs_const = !l.lhs.is_var && l.lhs.args.empty();
                    const bool rhs_const = !l.rhs.is_var && l.rhs.args.empty();
                    rewrite(rewrite, l.lhs, is_unit_pos_eq && rhs_const);
                    rewrite(rewrite, l.rhs, is_unit_pos_eq && lhs_const);
                } else {
                    for (RawTerm& a : l.args) rewrite(rewrite, a, false);
                }
            }
        }
        for (RawClause& def_cl : cse_defs) {
            raw_clauses_.push_back(std::move(def_cl));
        }
    }

    struct RawTermKey {
        FunId fun_id = 0;
        std::vector<VarId> args;
        bool operator==(const RawTermKey& o) const noexcept {
            return fun_id == o.fun_id && args == o.args;
        }
    };
    struct RawTermKeyHash {
        size_t operator()(const RawTermKey& k) const noexcept {
            size_t h = std::hash<uint32_t>{}(k.fun_id);
            for (VarId a : k.args) h ^= std::hash<uint32_t>{}(a) + 0x9e3779b9u + (h << 6) + (h >> 2);
            return h;
        }
    };

    VarId flatten_subterm(const RawTerm& t,
                          FmbFlatClause& fc,
                          std::unordered_map<RawTermKey, VarId, RawTermKeyHash>& memo) {
        if (t.is_var) return t.var_id;
        std::vector<VarId> flat_args;
        flat_args.reserve(t.args.size());
        for (const RawTerm& a : t.args) {
            flat_args.push_back(flatten_subterm(a, fc, memo));
        }
        RawTermKey key{t.fun_id, flat_args};
        if (auto it = memo.find(key); it != memo.end()) {
            return it->second;
        }
        VarId fresh = static_cast<VarId>(fc.var_sorts.size());
        fc.var_sorts.push_back(t.sort);
        FmbFlatLit def;
        def.kind = FmbFlatLit::Kind::EqFun;
        def.positive = false;
        def.sym = t.fun_id;
        def.lhs = fresh;
        def.args = std::move(flat_args);
        fc.lits.push_back(std::move(def));
        memo[std::move(key)] = fresh;
        return fresh;
    }

    static void lit_vars(const FmbFlatLit& l, std::vector<VarId>& out) {
        out.clear();
        auto add = [&](VarId v) {
            if (std::find(out.begin(), out.end(), v) == out.end()) out.push_back(v);
        };
        if (l.kind == FmbFlatLit::Kind::EqVar) {
            add(l.lhs);
            add(l.rhs);
        } else if (l.kind == FmbFlatLit::Kind::EqFun) {
            add(l.lhs);
            for (VarId a : l.args) add(a);
        } else {
            for (VarId a : l.args) add(a);
        }
    }

    static FmbFlatClause compact_flat_clause(const std::vector<SortId>& orig_var_sorts,
                                             std::vector<FmbFlatLit> lits) {
        FmbFlatClause out;
        std::unordered_map<VarId, VarId> remap;
        auto map_v = [&](VarId v) -> VarId {
            auto it = remap.find(v);
            if (it != remap.end()) return it->second;
            VarId nv = static_cast<VarId>(out.var_sorts.size());
            out.var_sorts.push_back(orig_var_sorts[v]);
            remap[v] = nv;
            return nv;
        };
        for (FmbFlatLit& l : lits) {
            if (l.kind == FmbFlatLit::Kind::EqVar) {
                l.lhs = map_v(l.lhs);
                l.rhs = map_v(l.rhs);
            } else if (l.kind == FmbFlatLit::Kind::EqFun) {
                l.lhs = map_v(l.lhs);
                for (VarId& a : l.args) a = map_v(a);
            } else {
                for (VarId& a : l.args) a = map_v(a);
            }
        }
        out.lits = std::move(lits);
        return out;
    }

    // Improved Vampire-style DefinitionIntroduction:
    //   1. Peel single literal with unique variable(s) and minimal shared vars.
    //   2. Fallback: eliminate variable `v_elim` whose incident literals cover the fewest
    //      total variables (strictly < nv), guaranteeing progress even on dense clauses!
    void split_and_emit_clause(FmbFlatClause fc) {
        constexpr size_t kSplitVarThreshold = 3;
        std::vector<FmbFlatClause> work;
        work.push_back(std::move(fc));

        size_t splits_done = 0;
        constexpr size_t kMaxSplitsPerClause = 96;

        while (!work.empty()) {
            FmbFlatClause cur = std::move(work.back());
            work.pop_back();

            if (cur.var_sorts.size() <= kSplitVarThreshold ||
                cur.lits.size() <= 2 ||
                splits_done >= kMaxSplitsPerClause) {
                prob_.clauses.push_back(std::move(cur));
                continue;
            }

            const size_t nv = cur.var_sorts.size();
            const size_t nl = cur.lits.size();
            std::vector<std::vector<VarId>> lvars(nl);
            std::vector<uint32_t> var_occ(nv, 0u);
            for (size_t i = 0; i < nl; ++i) {
                lit_vars(cur.lits[i], lvars[i]);
                for (VarId v : lvars[i]) ++var_occ[v];
            }

            int best_idx = -1;
            size_t best_shared = nv + 1;
            size_t best_unique = 0;
            for (size_t i = 0; i < nl; ++i) {
                size_t uniq = 0;
                size_t shared = 0;
                for (VarId v : lvars[i]) {
                    if (var_occ[v] == 1) ++uniq;
                    else ++shared;
                }
                if (uniq > 0 && shared <= 5) {
                    if (shared < best_shared || (shared == best_shared && uniq > best_unique)) {
                        best_shared = shared;
                        best_unique = uniq;
                        best_idx = static_cast<int>(i);
                    }
                }
            }

            std::vector<uint8_t> in_a(nl, 0);
            if (best_idx >= 0) {
                in_a[best_idx] = 1;
            } else {
                // Variable-elimination split: choose variable `v` whose incident literal set A
                // is a proper subset of `cur.lits` and minimizes `|vars(A)|` (with `|shared| <= 5`).
                int best_var = -1;
                size_t best_shared_cnt = nv + 1;
                size_t best_a_vars = nv + 1;
                for (VarId v = 0; v < nv; ++v) {
                    if (var_occ[v] == 0 || var_occ[v] == nl) continue;
                    std::vector<uint8_t> va(nv, 0), vb(nv, 0);
                    for (size_t i = 0; i < nl; ++i) {
                        bool has_v = std::find(lvars[i].begin(), lvars[i].end(), v) != lvars[i].end();
                        auto& dst = has_v ? va : vb;
                        for (VarId u : lvars[i]) dst[u] = 1;
                    }
                    size_t ca = 0, cb = 0, sh = 0;
                    for (VarId u = 0; u < nv; ++u) {
                        if (va[u]) ++ca;
                        if (vb[u]) ++cb;
                        if (va[u] && vb[u]) ++sh;
                    }
                    if (ca < nv && cb < nv && sh <= 5) {
                        if (sh < best_shared_cnt || (sh == best_shared_cnt && ca < best_a_vars)) {
                            best_shared_cnt = sh;
                            best_a_vars = ca;
                            best_var = static_cast<int>(v);
                        }
                    }
                }
                if (best_var >= 0) {
                    VarId bv = static_cast<VarId>(best_var);
                    for (size_t i = 0; i < nl; ++i) {
                        if (std::find(lvars[i].begin(), lvars[i].end(), bv) != lvars[i].end()) {
                            in_a[i] = 1;
                        }
                    }
                } else {
                    // Fallback: cannot split with <= 5 shared vars -> keep clause as-is.
                    prob_.clauses.push_back(std::move(cur));
                    continue;
                }
            }

            std::vector<uint8_t> var_in_a(nv, 0), var_in_b(nv, 0);
            for (size_t i = 0; i < nl; ++i) {
                auto& dst = in_a[i] ? var_in_a : var_in_b;
                for (VarId v : lvars[i]) dst[v] = 1;
            }
            std::vector<VarId> shared_vars;
            size_t count_a_vars = 0, count_b_vars = 0;
            for (VarId v = 0; v < nv; ++v) {
                if (var_in_a[v]) ++count_a_vars;
                if (var_in_b[v]) ++count_b_vars;
                if (var_in_a[v] && var_in_b[v]) shared_vars.push_back(v);
            }

            if (shared_vars.size() > 5 || count_a_vars >= nv || count_b_vars >= nv) {
                prob_.clauses.push_back(std::move(cur));
                continue;
            }

            std::vector<SortId> pred_sorts;
            pred_sorts.reserve(shared_vars.size());
            for (VarId v : shared_vars) pred_sorts.push_back(cur.var_sorts[v]);
            PredId def_pred = make_aux_pred(pred_sorts);

            FmbFlatLit pos_def;
            pos_def.kind = FmbFlatLit::Kind::Pred;
            pos_def.positive = true;
            pos_def.sym = def_pred;
            pos_def.args = shared_vars;

            FmbFlatLit neg_def = pos_def;
            neg_def.positive = false;

            std::vector<FmbFlatLit> lits_a, lits_b;
            for (size_t i = 0; i < nl; ++i) {
                if (in_a[i]) lits_a.push_back(std::move(cur.lits[i]));
                else lits_b.push_back(std::move(cur.lits[i]));
            }
            lits_a.push_back(std::move(pos_def));
            lits_b.push_back(std::move(neg_def));

            work.push_back(compact_flat_clause(cur.var_sorts, std::move(lits_b)));
            work.push_back(compact_flat_clause(cur.var_sorts, std::move(lits_a)));
            ++splits_done;
        }
    }

    void flatten_clause(const RawClause& rc) {
        FmbFlatClause fc;
        fc.var_sorts = rc.var_sorts;
        fc.lits.reserve(rc.lits.size() * 2);
        std::unordered_map<RawTermKey, VarId, RawTermKeyHash> memo;

        for (const RawLit& rl : rc.lits) {
            if (rl.kind == RawLit::Kind::Pred) {
                FmbFlatLit fl;
                fl.kind = FmbFlatLit::Kind::Pred;
                fl.positive = rl.positive;
                fl.sym = rl.pred_id;
                fl.args.reserve(rl.args.size());
                for (const RawTerm& a : rl.args) {
                    fl.args.push_back(flatten_subterm(a, fc, memo));
                }
                fc.lits.push_back(std::move(fl));
            } else {
                if (rl.lhs.is_var && rl.rhs.is_var) {
                    if (rl.lhs.var_id == rl.rhs.var_id) {
                        if (rl.positive) return;
                        continue;
                    }
                    FmbFlatLit fl;
                    fl.kind = FmbFlatLit::Kind::EqVar;
                    fl.positive = rl.positive;
                    fl.sym = rl.eq_sort;
                    fl.lhs = std::min(rl.lhs.var_id, rl.rhs.var_id);
                    fl.rhs = std::max(rl.lhs.var_id, rl.rhs.var_id);
                    fc.lits.push_back(std::move(fl));
                } else if (!rl.lhs.is_var && rl.rhs.is_var) {
                    FmbFlatLit fl;
                    fl.kind = FmbFlatLit::Kind::EqFun;
                    fl.positive = rl.positive;
                    fl.sym = rl.lhs.fun_id;
                    fl.lhs = rl.rhs.var_id;
                    fl.args.reserve(rl.lhs.args.size());
                    for (const RawTerm& a : rl.lhs.args) {
                        fl.args.push_back(flatten_subterm(a, fc, memo));
                    }
                    fc.lits.push_back(std::move(fl));
                } else if (rl.lhs.is_var && !rl.rhs.is_var) {
                    FmbFlatLit fl;
                    fl.kind = FmbFlatLit::Kind::EqFun;
                    fl.positive = rl.positive;
                    fl.sym = rl.rhs.fun_id;
                    fl.lhs = rl.lhs.var_id;
                    fl.args.reserve(rl.rhs.args.size());
                    for (const RawTerm& a : rl.rhs.args) {
                        fl.args.push_back(flatten_subterm(a, fc, memo));
                    }
                    fc.lits.push_back(std::move(fl));
                } else {
                    VarId rhs_v = flatten_subterm(rl.rhs, fc, memo);
                    FmbFlatLit fl;
                    fl.kind = FmbFlatLit::Kind::EqFun;
                    fl.positive = rl.positive;
                    fl.sym = rl.lhs.fun_id;
                    fl.lhs = rhs_v;
                    fl.args.reserve(rl.lhs.args.size());
                    for (const RawTerm& a : rl.lhs.args) {
                        fl.args.push_back(flatten_subterm(a, fc, memo));
                    }
                    fc.lits.push_back(std::move(fl));
                }
            }
        }
        // Deduplicate flat literals and drop tautological clauses (e.g. `L ∨ ¬L` from `(= (= c x) (= x c))`)!
        std::vector<FmbFlatLit> dedup_lits;
        dedup_lits.reserve(fc.lits.size());
        for (const FmbFlatLit& lit : fc.lits) {
            bool dup = false;
            for (const FmbFlatLit& ex : dedup_lits) {
                if (ex.kind == lit.kind && ex.sym == lit.sym &&
                    ex.lhs == lit.lhs && ex.rhs == lit.rhs && ex.args == lit.args) {
                    if (ex.positive != lit.positive) return; // Tautology!
                    dup = true;
                    break;
                }
            }
            if (!dup) dedup_lits.push_back(lit);
        }
        fc.lits = std::move(dedup_lits);
        if (fc.lits.empty()) {
            prob_.trivially_unsat = true;
            return;
        }
        split_and_emit_clause(compact_flat_clause(fc.var_sorts, std::move(fc.lits)));
    }

    Theory& th_;
    FmbProblem& prob_;
    std::vector<RawClause> raw_clauses_;
    uint64_t skolem_ctr_ = 0;
    uint64_t aux_pred_ctr_ = 0;
};

} // namespace

FmbProblem build_fmb_problem(Theory& th, std::span<Term* const> assertions) {
    FmbProblem prob;
    FmbBuilder builder(th, prob);
    if (!builder.run(assertions)) {
        prob.eligible = false;
    }
    return prob;
}

} // namespace helix::fmb
