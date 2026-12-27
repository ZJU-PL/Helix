#include "model/mbp/mbi.hpp"

#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"
#include "option/option_map.hpp"
#include "smtlib2/helix_solver.hpp"
#include "util/logger.hpp"

#include <algorithm>
#include <unordered_map>
#include <unordered_set>

namespace helix::mbp {

namespace {

class MbiNullLogger : public LogProxy {
public:
    void log(int, const std::string&) override {}
};

// Lightweight self-contained Theory-to-Theory AST translator (sorts, datatypes, funs, terms).
class MbiTranslator {
public:
    MbiTranslator(Theory& src, Theory& dst) : src_(src), dst_(dst) {}

    void bind_var(TermVariable* v, Term* dst_t) { var_map_[v] = dst_t; }
    void bind_const(Term* src_c, Term* dst_t) { term_map_[src_c] = dst_t; }

    void ensure_datatype_cloned(SortSymbol* ss) {
        if (!ss || !ss->is_datatype() || sort_sym_map_.count(ss)) return;
        if (SortSymbol* existing = dst_.lookup_sort_symbol(ss->name())) {
            sort_sym_map_[ss] = existing;
            return;
        }
        SortSymbol* dst_sym = dst_.declare_datatype_symbol(ss->name(), ss->num_params());
        sort_sym_map_[ss] = dst_sym;

        std::vector<Sort*> new_params;
        std::vector<std::pair<SortSymbol*, Sort*>> prev_sort_vars;
        for (uint32_t pi = 0; pi < ss->dt_params().size(); ++pi) {
            Sort* op = ss->dt_params()[pi];
            auto pit = sort_var_map_.find(op->symbol());
            prev_sort_vars.emplace_back(op->symbol(), pit != sort_var_map_.end() ? pit->second : nullptr);
            Sort* np = dst_.create_sort_variable(op->name(), pi);
            sort_var_map_[op->symbol()] = np;
            new_params.push_back(np);
        }
        std::vector<DataTypeConstructor> new_ctors;
        for (const auto& oc : ss->dt_constructors()) {
            DataTypeConstructor nc;
            nc.name = dst_.intern_string(oc.name);
            for (size_t si = 0; si < oc.selectors.size(); ++si) {
                nc.selectors.push_back(dst_.intern_string(oc.selectors[si]));
                nc.selector_sorts.push_back(translate_sort(oc.selector_sorts[si]));
            }
            new_ctors.push_back(std::move(nc));
        }
        for (const auto& [sym, old_s] : prev_sort_vars) {
            if (old_s) sort_var_map_[sym] = old_s;
            else sort_var_map_.erase(sym);
        }
        dst_.register_datatype_constructors(dst_sym, new_params, new_ctors);
    }

    void clone_datatypes() {
        if (cloned_dts_) return;
        cloned_dts_ = true;
        for (const auto& e : src_.declared_sorts()) {
            SortSymbol* ss = e.value;
            if (!ss || ss->is_internal()) continue;
            if (ss->is_datatype()) {
                ensure_datatype_cloned(ss);
            } else if (!dst_.lookup_sort_symbol(ss->name())) {
                dst_.declare_sort(ss->name(), ss->num_params());
            }
        }
    }

    Sort* translate_sort(Sort* s) {
        if (!s) return nullptr;
        if (auto it = sort_map_.find(s); it != sort_map_.end()) return it->second;
        Sort* rs = s->real_sort();
        if (rs->symbol()->is_sort_variable()) {
            if (auto vit = sort_var_map_.find(rs->symbol()); vit != sort_var_map_.end()) {
                return sort_map_[s] = vit->second;
            }
            Sort* np = dst_.create_sort_variable(rs->name(), rs->symbol()->sort_var_pos());
            sort_var_map_[rs->symbol()] = np;
            return sort_map_[s] = np;
        }
        if (rs->is_bool_sort()) return sort_map_[s] = dst_.bool_sort();
        if (rs->is_int_sort()) return sort_map_[s] = dst_.int_sort();
        if (rs->is_real_sort()) return sort_map_[s] = dst_.real_sort();
        if (rs->is_bitvec_sort()) return sort_map_[s] = dst_.get_bitvec_sort(rs->bitvec_width());
        if (rs->is_fp_sort()) return sort_map_[s] = dst_.get_fp_sort(rs->fp_exp_width(), rs->fp_sig_width());
        if (rs->is_rm_sort()) return sort_map_[s] = dst_.get_rm_sort();
        if (rs->is_finite_field_sort()) return sort_map_[s] = dst_.get_finite_field_sort(rs->ff_order());
        if (rs->is_array_sort()) {
            return sort_map_[s] = dst_.get_array_sort(translate_sort(rs->args()[0]),
                                                      translate_sort(rs->args()[1]));
        }
        if (rs->symbol()->is_datatype()) {
            ensure_datatype_cloned(rs->symbol());
        } else if (!rs->symbol()->is_internal() && !dst_.lookup_sort_symbol(rs->name())) {
            dst_.declare_sort(rs->name(), rs->num_args());
        }
        std::vector<Sort*> args;
        args.reserve(rs->num_args());
        for (Sort* a : rs->args()) args.push_back(translate_sort(a));
        return sort_map_[s] = dst_.get_sort(rs->name(), rs->indices(), args);
    }

    FunctionSymbol* translate_fun(FunctionSymbol* fn) {
        if (!fn) return nullptr;
        if (auto it = fun_map_.find(fn); it != fun_map_.end()) return it->second;
        std::vector<Sort*> ps;
        ps.reserve(fn->param_sorts().size());
        for (Sort* s : fn->param_sorts()) ps.push_back(translate_sort(s));
        Sort* ret = translate_sort(fn->return_sort());

        FunctionSymbol* res = nullptr;
        if (fn->is_model_value()) {
            res = dst_.get_or_create_model_value(fn->name(), ret);
        } else if (fn->is_constructor() || fn->is_selector() || fn->is_tester()) {
            res = dst_.get_function_with_result(fn->name(), fn->indices(), ret, ps);
        } else if (!fn->is_intern()) {
            res = dst_.lookup_declared_fun(fn->name());
            if (!res || !res->matches_signature(fn->name(), fn->indices(), ps, ret)) {
                if (!res) {
                    res = dst_.declare_fun(fn->name(), ps, ret);
                } else {
                    res = dst_.get_or_create_instantiated_fun(fn->name(), fn->indices(), ps, ret, fn->flags());
                }
            }
        } else if (fn->is_uninterpreted_internal()) {
            res = dst_.get_or_create_instantiated_fun(fn->name(), fn->indices(), ps, ret, fn->flags());
        } else {
            try {
                res = dst_.get_function_with_result(fn->name(), fn->indices(), ret, ps);
            } catch (const SMTLIBException&) {
                res = dst_.get_or_create_instantiated_fun(fn->name(), fn->indices(), ps, ret, fn->flags());
            }
        }
        return fun_map_[fn] = res;
    }

    Term* translate(Term* t) {
        if (!t) return nullptr;
        if (auto it = term_map_.find(t); it != term_map_.end()) return it->second;
        if (t->is_variable()) {
            TermVariable* tv = t->as_var();
            if (auto vit = var_map_.find(tv); vit != var_map_.end()) return vit->second;
            TermVariable* ntv = dst_.create_fresh_term_variable(tv->name(), translate_sort(tv->sort()));
            var_map_[tv] = ntv;
            return ntv;
        }
        if (t->is_constant()) {
            const auto* ct = t->as_const();
            Sort* ds = translate_sort(ct->sort());
            Term* res = nullptr;
            if (ct->is_bitvec()) {
                res = dst_.bitvec_const(ct->as_bigint(), ds->bitvec_width());
            } else if (ct->is_fp()) {
                res = dst_.fp_const(ct->as_bigint(), ds->fp_exp_width(), ds->fp_sig_width());
            } else if (ct->is_finite_field()) {
                res = dst_.ff_const(ct->as_bigint(), ds->ff_order());
            } else if (ct->is_string()) {
                res = dst_.string_lit(ct->raw_string());
            } else if (ct->is_numeral()) {
                res = dst_.numeral(ct->as_bigint(), ds);
            } else if (ct->is_decimal()) {
                res = dst_.decimal(ct->raw_string());
            } else {
                res = dst_.constant(ct->rational(), ds);
            }
            return term_map_[t] = res;
        }
        if (t->is_annotated()) {
            Term* res = translate(t->as_annot()->subterm());
            return term_map_[t] = res;
        }
        if (t->is_let()) {
            return translate(formula_unlet(t));
        }
        if (t->is_application()) {
            auto* app = t->as_app();
            FunctionSymbol* fn = app->function();
            if (fn->is_defined() && fn->definition()) {
                return translate(expand_definitions(src_, t));
            }
            std::vector<Term*> args;
            args.reserve(app->num_params());
            for (Term* p : app->parameters()) args.push_back(translate(p));
            FunctionSymbol* df = translate_fun(fn);
            Term* res = df ? dst_.term(df, args) : nullptr;
            return term_map_[t] = res;
        }
        return nullptr;
    }

private:
    Theory& src_;
    Theory& dst_;
    bool cloned_dts_ = false;
    std::unordered_map<SortSymbol*, SortSymbol*> sort_sym_map_;
    std::unordered_map<SortSymbol*, Sort*> sort_var_map_;
    std::unordered_map<Sort*, Sort*> sort_map_;
    std::unordered_map<FunctionSymbol*, FunctionSymbol*> fun_map_;
    std::unordered_map<TermVariable*, Term*> var_map_;
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> term_map_;
};

void collect_symbols(Term* root,
                     std::unordered_set<TermVariable*>& out_vars,
                     std::unordered_set<Term*, TermPtrHash, TermPtrEq>& out_consts,
                     bool& out_has_bv,
                     bool& out_has_arith,
                     bool& out_has_dt) {
    if (!root) return;
    std::unordered_set<const Term*> vis;
    std::vector<Term*> stk{root};
    while (!stk.empty()) {
        Term* t = stk.back();
        stk.pop_back();
        if (!t || !vis.insert(t).second) continue;
        if (t->sort()) {
            Sort* rs = t->sort()->real_sort();
            if (rs->is_bitvec_sort()) out_has_bv = true;
            if (rs->is_int_sort() || rs->is_real_sort()) out_has_arith = true;
            if (rs->symbol()->is_datatype()) out_has_dt = true;
        }
        if (t->is_variable()) {
            out_vars.insert(t->as_var());
        } else if (t->is_annotated()) {
            stk.push_back(t->as_annot()->subterm());
        } else if (t->is_let()) {
            for (Term* v : t->as_let()->values()) stk.push_back(v);
            stk.push_back(t->as_let()->subterm());
        } else if (t->is_application()) {
            auto* app = t->as_app();
            FunctionSymbol* fn = app->function();
            if (app->num_params() == 0 && fn->is_uninterpreted() &&
                !fn->is_defined() && !fn->is_constructor() &&
                !fn->is_selector() && !fn->is_tester() && !fn->is_model_value()) {
                out_consts.insert(t);
            }
            for (Term* p : app->parameters()) stk.push_back(p);
        }
    }
}

void collect_atoms(Term* root, std::vector<Term*>& out_atoms,
                   std::unordered_set<Term*, TermPtrHash, TermPtrEq>& seen) {
    if (!root) return;
    std::unordered_set<const Term*> vis;
    std::vector<Term*> stk{root};
    while (!stk.empty()) {
        Term* t = stk.back();
        stk.pop_back();
        if (!t || !vis.insert(t).second) continue;
        if (t->is_annotated()) {
            stk.push_back(t->as_annot()->subterm());
            continue;
        }
        if (t->is_let()) {
            stk.push_back(formula_unlet(t));
            continue;
        }
        if (!t->is_application()) {
            if (t->is_variable() && t->sort()->is_bool_sort() && seen.insert(t).second) {
                out_atoms.push_back(t);
            }
            continue;
        }
        auto* app = t->as_app();
        std::string_view nm = app->function()->name();
        if (t->sort()->is_bool_sort()) {
            if (nm == smtlib::AND || nm == smtlib::OR || nm == smtlib::NOT ||
                nm == smtlib::IMPLIES || nm == smtlib::XOR) {
                for (Term* p : app->parameters()) stk.push_back(p);
                continue;
            }
            if (nm == smtlib::ITE && app->num_params() == 3) {
                for (Term* p : app->parameters()) stk.push_back(p);
                continue;
            }
            if (nm == smtlib::EQUALS && app->num_params() == 2 &&
                app->param(0)->sort()->is_bool_sort()) {
                for (Term* p : app->parameters()) stk.push_back(p);
                continue;
            }
            if (t != app->function()->theory()->true_term() &&
                t != app->function()->theory()->false_term() &&
                seen.insert(t).second) {
                out_atoms.push_back(t);
            }
        }
        for (Term* p : app->parameters()) stk.push_back(p);
    }
}

void flatten_conj(Term* f, std::vector<Term*>& out) {
    if (!f) return;
    while (f->is_annotated()) f = f->as_annot()->subterm();
    if (f->is_application() && f->as_app()->function()->name() == smtlib::AND) {
        for (Term* p : f->as_app()->parameters()) flatten_conj(p, out);
        return;
    }
    out.push_back(f);
}

// Rewrite equalities `t = C(a_1, ..., a_k)` (where `t` is pure-shared Datatype and `C` is a
// constructor whose arguments contain local/eliminated symbols) into
//   `((_ is C) t) /\ (sel_1(t) = a_1) /\ ... /\ (sel_k(t) = a_k)`
// recursively so downstream LIA/LRA/BV/Array MBP sees linear equalities `sel_i(t) = elim_var`
// instead of enumerating concrete constructor instances!
void destructure_shared_dt_eqs(
    Theory& th,
    std::vector<Term*>& lits,
    const std::unordered_set<TermVariable*>& shared_vars,
    const std::unordered_set<Term*, TermPtrHash, TermPtrEq>& shared_consts,
    bool (*is_pure_fn)(Term*, const std::unordered_set<TermVariable*>&,
                       const std::unordered_set<Term*, TermPtrHash, TermPtrEq>&)) {
    std::vector<Term*> out;
    out.reserve(lits.size() * 2);
    auto expand_eq = [&](auto&& self, Term* lhs, Term* rhs, int depth) -> bool {
        if (depth > 8 || !lhs || !rhs) return false;
        Term* dt_t = nullptr;
        ApplicationTerm* ctor_app = nullptr;
        if (rhs->is_application() && rhs->as_app()->function()->is_constructor() &&
            is_pure_fn(lhs, shared_vars, shared_consts) &&
            !is_pure_fn(rhs, shared_vars, shared_consts)) {
            dt_t = lhs;
            ctor_app = rhs->as_app();
        } else if (lhs->is_application() && lhs->as_app()->function()->is_constructor() &&
                   is_pure_fn(rhs, shared_vars, shared_consts) &&
                   !is_pure_fn(lhs, shared_vars, shared_consts)) {
            dt_t = rhs;
            ctor_app = lhs->as_app();
        }
        if (!dt_t || !ctor_app) return false;
        Sort* dt_s = dt_t->sort()->real_sort();
        SortSymbol* ss = dt_s->symbol();
        if (!ss || !ss->is_datatype()) return false;
        std::string_view cname = ctor_app->function()->name();
        const DataTypeConstructor* matched = nullptr;
        size_t cidx = 0;
        for (size_t i = 0; i < ss->dt_constructors().size(); ++i) {
            if (ss->dt_constructors()[i].name == cname) {
                matched = &ss->dt_constructors()[i];
                cidx = i;
                break;
            }
        }
        if (!matched || matched->selectors.size() != ctor_app->num_params()) return false;
        Sort* dt1[1] = {dt_s};
        std::string_view idx_c[1] = {cname};
        FunctionSymbol* tester = th.get_function_with_result(smtlib::IS, idx_c, th.bool_sort(), dt1);
        if (tester) out.push_back(th.term(tester, dt_t));
        for (size_t si = 0; si < matched->selectors.size(); ++si) {
            FunctionSymbol* sel = th.instantiate_dt_selector(ss, cidx, si, dt_s->args());
            if (!sel) continue;
            Term* sel_t = th.term(sel, dt_t);
            Term* arg_t = ctor_app->param(si);
            if (!self(self, sel_t, arg_t, depth + 1)) {
                out.push_back(th.mk_eq(sel_t, arg_t));
            }
        }
        return true;
    };

    for (Term* l : lits) {
        if (l && l->is_application() && l->as_app()->function()->name() == smtlib::EQUALS &&
            l->as_app()->num_params() == 2) {
            if (expand_eq(expand_eq, l->as_app()->param(0), l->as_app()->param(1), 0)) {
                continue;
            }
        }
        out.push_back(l);
    }
    lits = std::move(out);
}

Term* mk_conj_list(Theory& th, const std::vector<Term*>& lits) {
    std::vector<Term*> clean;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen;
    for (Term* l : lits) {
        if (!l || l == th.true_term()) continue;
        if (l == th.false_term()) return th.false_term();
        if (seen.insert(l).second) clean.push_back(l);
    }
    if (clean.empty()) return th.true_term();
    if (clean.size() == 1) return clean[0];
    return th.mk_and(clean);
}

Term* mk_disj_list(Theory& th, const std::vector<Term*>& disjuncts) {
    std::vector<Term*> clean;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen;
    for (Term* d : disjuncts) {
        if (!d || d == th.false_term()) continue;
        if (d == th.true_term()) return th.true_term();
        if (seen.insert(d).second) clean.push_back(d);
    }
    if (clean.empty()) return th.false_term();
    if (clean.size() == 1) return clean[0];
    return th.mk_or(clean);
}

bool is_pure_shared(Term* root,
                    const std::unordered_set<TermVariable*>& shared_vars,
                    const std::unordered_set<Term*, TermPtrHash, TermPtrEq>& shared_consts) {
    if (!root) return false;
    std::unordered_set<const Term*> vis;
    std::vector<Term*> stk{root};
    while (!stk.empty()) {
        Term* t = stk.back();
        stk.pop_back();
        if (!t || !vis.insert(t).second) continue;
        if (t->is_variable()) {
            if (!shared_vars.count(t->as_var())) return false;
        } else if (t->is_annotated()) {
            stk.push_back(t->as_annot()->subterm());
        } else if (t->is_let()) {
            for (Term* v : t->as_let()->values()) stk.push_back(v);
            stk.push_back(t->as_let()->subterm());
        } else if (t->is_quantified()) {
            return false;
        } else if (t->is_application()) {
            auto* app = t->as_app();
            FunctionSymbol* fn = app->function();
            if (fn->is_uninterpreted() && !fn->is_defined() &&
                !fn->is_constructor() && !fn->is_selector() &&
                !fn->is_tester() && !fn->is_model_value()) {
                if (app->num_params() != 0 || !shared_consts.count(t)) {
                    // Uninterpreted n-ary function symbols: allow only if all args are shared
                    // (caller tracks 0-ary constants; n-ary UFs must be checked conservatively)
                    if (app->num_params() == 0) return false;
                }
            }
            for (Term* p : app->parameters()) stk.push_back(p);
        }
    }
    return true;
}

struct MbiWorker {
    Theory& parent_th;
    const TimeoutHandler* timeout = nullptr;
    std::unique_ptr<MbiNullLogger> logger;
    std::unique_ptr<OptionMap> opts;
    std::unique_ptr<HelixSolver> solver;
    MbiTranslator to_w;
    MbiTranslator from_w;
    std::unordered_map<TermVariable*, Term*> var_to_sk;
    std::unordered_map<Term*, TermVariable*, TermPtrHash, TermPtrEq> sk_to_var;
    uint32_t sk_ctr = 0;

    MbiWorker(Theory& pth, const TimeoutHandler* to, const std::string& sat_solver, bool pure_bv)
        : parent_th(pth),
          timeout(to),
          logger(std::make_unique<MbiNullLogger>()),
          opts(std::make_unique<OptionMap>(*logger, false)),
          solver(std::make_unique<HelixSolver>(*opts)),
          to_w(pth, solver->theory()),
          from_w(solver->theory(), pth) {
        solver->set_option(smtlib::STRICT_LOGIC_CHECK, false);
        solver->set_option(smtlib::GLOBAL_DECLARATIONS, true);
        solver->set_option(smtlib::PRODUCE_MODELS, true);
        solver->set_option(smtlib::PRODUCE_UNSAT_ASSUMPTIONS, true);
        solver->set_option(":core-preproc", false);
        solver->set_option(":ef-solver", std::string("off"));
        solver->set_option(":qsat-solver", std::string("off"));
        solver->set_option(":diff-logic-fast", false);
        solver->set_option(":mcsat", std::string("off"));
        if (!sat_solver.empty() && sat_solver != "auto") {
            solver->set_option(":sat-solver", sat_solver);
        }
        solver->set_logic(pure_bv ? "QF_BV" : "ALL");
        to_w.clone_datatypes();
    }

    void sync_timeout() {
        if (!timeout) return;
        if (timeout->is_termination_requested()) {
            solver->request_cancel();
        } else if (timeout->has_timeout()) {
            solver->set_option(smtlib::TIMEOUT, std::max<int64_t>(1, timeout->remaining_ms()));
        }
    }

    Term* bind_var(TermVariable* v) {
        if (auto it = var_to_sk.find(v); it != var_to_sk.end()) return it->second;
        Sort* ws = to_w.translate_sort(v->sort());
        std::string nm = "@mbi_v_" + std::to_string(sk_ctr++);
        FunctionSymbol* fs = solver->theory().declare_fun(nm, {}, ws);
        Term* sk = solver->theory().term(fs);
        var_to_sk[v] = sk;
        sk_to_var[sk] = v;
        to_w.bind_var(v, sk);
        from_w.bind_const(sk, v);
        return sk;
    }

    Term* to_worker(Term* parent_t) {
        if (!parent_t) return nullptr;
        for (TermVariable* fv : parent_t->free_vars()) bind_var(fv);
        return to_w.translate(parent_t);
    }

    Term* eval_parent(Term* parent_t) {
        Term* wt = to_worker(parent_t);
        if (!wt) return nullptr;
        Term* arr[1] = {wt};
        auto vals = solver->get_value(arr);
        if (vals.empty() || !vals[0].value) return nullptr;
        return from_w.translate(vals[0].value);
    }
};

MbiResult run_mbi_single_direction(Theory& th,
                                   Term* formula_a,
                                   Term* formula_b,
                                   const std::unordered_set<TermVariable*>& shared_var_set,
                                   const std::vector<TermVariable*>& shared_var_vec,
                                   const std::unordered_set<Term*, TermPtrHash, TermPtrEq>& shared_const_set,
                                   const std::vector<Term*>& shared_const_vec,
                                   const MbiConfig& cfg,
                                   const TimeoutHandler* timeout) {
    MbiResult res;
    if (!formula_a || !formula_b) return res;
    formula_a = expand_definitions(th, formula_unlet(formula_a));
    formula_b = expand_definitions(th, formula_unlet(formula_b));
    if (formula_a == th.false_term()) {
        res.status = MbiStatus::INTERPOLATED;
        res.interpolant = th.false_term();
        return res;
    }
    if (formula_b == th.false_term()) {
        res.status = MbiStatus::INTERPOLATED;
        res.interpolant = th.true_term();
        return res;
    }

    std::unordered_set<TermVariable*> vars_a, vars_b;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> consts_a, consts_b;
    bool has_bv = false, has_arith = false, has_dt = false;
    collect_symbols(formula_a, vars_a, consts_a, has_bv, has_arith, has_dt);
    collect_symbols(formula_b, vars_b, consts_b, has_bv, has_arith, has_dt);

    // Local symbols in A to project away via MBP
    std::vector<Term*> elim_a;
    for (TermVariable* v : vars_a) {
        if (!shared_var_set.count(v)) elim_a.push_back(v);
    }
    for (Term* c : consts_a) {
        if (!shared_const_set.count(c)) elim_a.push_back(c);
    }

    const bool pure_bv = has_bv && !has_arith && !has_dt;
    MbiWorker wa(th, timeout, cfg.sat_solver, pure_bv);
    MbiWorker wb(th, timeout, cfg.sat_solver, pure_bv);

    Term* wa_form = wa.to_worker(formula_a);
    Term* wb_form = wb.to_worker(formula_b);
    if (!wa_form || !wb_form) return res;
    wa.solver->assert_term(wa_form);
    wb.solver->assert_term(wb_form);

    // Optional dual solver on !A to extract minimal model-true implicants before MBP!
    std::unique_ptr<MbiWorker> wdual;
    std::vector<Term*> a_atoms;
    if (cfg.use_dual_implicant && !elim_a.empty()) {
        std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_atoms;
        collect_atoms(formula_a, a_atoms, seen_atoms);
        if (!a_atoms.empty() && a_atoms.size() <= 96u) {
            wdual = std::make_unique<MbiWorker>(th, timeout, cfg.sat_solver, pure_bv);
            Term* wna = wdual->to_worker(th.mk_not(formula_a));
            if (wna) {
                wdual->solver->assert_term(wna);
            } else {
                wdual.reset();
            }
        }
    }

    std::vector<Term*> disjuncts;
    disjuncts.reserve(cfg.max_disjuncts);

    for (uint32_t iter = 0; iter < cfg.max_iters && disjuncts.size() < cfg.max_disjuncts; ++iter) {
        if (timeout && timeout->is_termination_requested()) {
            res.status = MbiStatus::UNKNOWN;
            return res;
        }
        res.iterations = iter + 1;
        wa.sync_timeout();
        LBool ra = wa.solver->check_sat();
        if (ra == LBool::UNSAT) {
            res.status = MbiStatus::INTERPOLATED;
            res.interpolant = mk_disj_list(th, disjuncts);
            return res;
        }
        if (ra != LBool::SAT) {
            res.status = MbiStatus::UNKNOWN;
            return res;
        }

        // Cache model evaluations on wa during this iteration
        std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> eval_cache;
        EvalFn eval_a = [&](Term* t) -> Term* {
            if (!t) return nullptr;
            if (auto it = eval_cache.find(t); it != eval_cache.end()) return it->second;
            Term* v = wa.eval_parent(t);
            eval_cache[t] = v;
            return v;
        };

        // 1. Obtain compact model-true implicant cube of A (using dual UNSAT core if available!)
        std::vector<Term*> imp_lits;
        bool got_dual = false;
        if (wdual) {
            wdual->sync_timeout();
            std::vector<Term*> d_assumps;
            std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> dw_to_orig;
            d_assumps.reserve(a_atoms.size());
            for (Term* at : a_atoms) {
                Term* v = eval_a(at);
                Term* lit = nullptr;
                if (v == th.true_term()) lit = at;
                else if (v == th.false_term()) lit = th.mk_not(at);
                if (!lit) continue;
                Term* wl = wdual->to_worker(lit);
                if (wl && dw_to_orig.emplace(wl, lit).second) {
                    d_assumps.push_back(wl);
                }
            }
            if (!d_assumps.empty() && wdual->solver->check_sat_assuming(d_assumps) == LBool::UNSAT) {
                auto dcore = wdual->solver->get_unsat_assumptions();
                for (Term* wc : dcore) {
                    if (auto it = dw_to_orig.find(wc); it != dw_to_orig.end()) {
                        imp_lits.push_back(it->second);
                    }
                }
                got_dual = !imp_lits.empty();
            }
        }
        if (!got_dual) {
            Term* fa_arr[1] = {formula_a};
            if (!collect_implicant_cube(th, eval_a, fa_arr, imp_lits) || imp_lits.empty()) {
                imp_lits.clear();
                imp_lits.push_back(formula_a);
            }
        }

        // 2. Destructure shared-DT constructor equalities `t = C(local_args...)` before MBP
        //    so LIA/LRA/BV/Array projection sees `sel_i(t) = local_arg` directly!
        if (has_dt && !elim_a.empty()) {
            destructure_shared_dt_eqs(th, imp_lits, shared_var_set, shared_const_set, is_pure_shared);
        }

        // 3. Project A-local variables out via multi-theory MBP
        Term* proj_cube = nullptr;
        if (elim_a.empty()) {
            Term* cand = mk_conj_list(th, imp_lits);
            if (is_pure_shared(cand, shared_var_set, shared_const_set)) {
                proj_cube = cand;
            }
        } else {
            try {
                Term* mp = generalize_model(th, eval_a, imp_lits, elim_a, GenMode::PROJ_LOCAL, 8);
                if (mp && mp != th.false_term()) {
                    // If MBP produced a disjunction (e.g. from DT/Array splits), extract its model-true cube
                    std::vector<Term*> mp_lits;
                    Term* mp_arr[1] = {mp};
                    if (collect_implicant_cube(th, eval_a, mp_arr, mp_lits) && !mp_lits.empty()) {
                        Term* mc = mk_conj_list(th, mp_lits);
                        if (is_pure_shared(mc, shared_var_set, shared_const_set)) {
                            proj_cube = mc;
                        }
                    } else if (is_pure_shared(mp, shared_var_set, shared_const_set)) {
                        proj_cube = mp;
                    }
                }
            } catch (...) {
                proj_cube = nullptr;
            }
        }

        auto build_point_cube = [&]() -> Term* {
            std::vector<Term*> eqs;
            for (TermVariable* sv : shared_var_vec) {
                Term* v = eval_a(sv);
                if (v && v->free_vars().empty()) eqs.push_back(th.mk_eq(sv, v));
            }
            for (Term* sc : shared_const_vec) {
                Term* v = eval_a(sc);
                if (v && v->free_vars().empty()) eqs.push_back(th.mk_eq(sc, v));
            }
            return mk_conj_list(th, eqs);
        };

        if (!proj_cube) proj_cube = build_point_cube();

        // 3. Check proj_cube against B and shrink to a minimal UNSAT core!
        auto block_in_b = [&](Term* cand_cube, Term*& out_core_cube) -> LBool {
            std::vector<Term*> lits;
            flatten_conj(cand_cube, lits);
            std::vector<Term*> clean;
            for (Term* l : lits) {
                if (l && l != th.true_term()) clean.push_back(l);
            }
            wb.sync_timeout();
            if (clean.empty()) {
                LBool rb = wb.solver->check_sat();
                if (rb == LBool::UNSAT) out_core_cube = th.true_term();
                return rb;
            }
            std::vector<Term*> w_assumps;
            std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> w_to_orig;
            w_assumps.reserve(clean.size());
            for (Term* l : clean) {
                Term* wl = wb.to_worker(l);
                if (wl && w_to_orig.emplace(wl, l).second) {
                    w_assumps.push_back(wl);
                }
            }
            LBool rb = wb.solver->check_sat_assuming(w_assumps);
            if (rb != LBool::UNSAT) return rb;

            auto raw_core = wb.solver->get_unsat_assumptions();
            std::vector<Term*> core_w;
            for (Term* wc : raw_core) {
                if (w_to_orig.count(wc)) core_w.push_back(wc);
            }
            if (core_w.empty()) {
                out_core_cube = th.true_term();
                return LBool::UNSAT;
            }

            // 1-pass greedy UNSAT core minimization on compact cores
            if (core_w.size() >= 2 && core_w.size() <= cfg.max_core_minimize_lits) {
                for (size_t i = core_w.size(); i-- > 0;) {
                    if (timeout && timeout->is_termination_requested()) break;
                    std::vector<Term*> trial;
                    trial.reserve(core_w.size() - 1);
                    for (size_t j = 0; j < core_w.size(); ++j) {
                        if (j != i) trial.push_back(core_w[j]);
                    }
                    wb.sync_timeout();
                    LBool tr = trial.empty() ? wb.solver->check_sat()
                                             : wb.solver->check_sat_assuming(trial);
                    if (tr == LBool::UNSAT) {
                        core_w.erase(core_w.begin() + static_cast<ptrdiff_t>(i));
                    }
                }
            }

            std::vector<Term*> core_parent;
            core_parent.reserve(core_w.size());
            for (Term* wc : core_w) core_parent.push_back(w_to_orig[wc]);
            out_core_cube = mk_conj_list(th, core_parent);
            return LBool::UNSAT;
        };

        Term* core_cube = nullptr;
        LBool rb = block_in_b(proj_cube, core_cube);
        if (rb == LBool::SAT) {
            // If MBP over-approximated, retry with exact model-point cube on shared symbols.
            Term* pt_cube = build_point_cube();
            if (pt_cube != proj_cube) {
                rb = block_in_b(pt_cube, core_cube);
            }
            if (rb == LBool::SAT) {
                res.status = MbiStatus::SAT;
                return res;
            }
        }
        if (rb != LBool::UNSAT || !core_cube) {
            res.status = MbiStatus::UNKNOWN;
            return res;
        }

        if (core_cube == th.true_term()) {
            res.status = MbiStatus::INTERPOLATED;
            res.interpolant = th.true_term();
            return res;
        }
        disjuncts.push_back(core_cube);
        Term* w_block = wa.to_worker(th.mk_not(core_cube));
        if (!w_block) {
            res.status = MbiStatus::UNKNOWN;
            return res;
        }
        wa.solver->assert_term(w_block);
    }

    res.status = MbiStatus::UNKNOWN;
    return res;
}

} // namespace

MbiResult compute_mbi_interpolant(Theory& th,
                                  Term* formula_a,
                                  Term* formula_b,
                                  std::span<TermVariable* const> shared_vars,
                                  std::span<Term* const> shared_consts,
                                  const MbiConfig& cfg,
                                  const TimeoutHandler* timeout) {
    MbiResult res;
    if (!formula_a || !formula_b) return res;

    std::unordered_set<TermVariable*> sv_set(shared_vars.begin(), shared_vars.end());
    std::vector<TermVariable*> sv_vec(shared_vars.begin(), shared_vars.end());
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> sc_set(shared_consts.begin(), shared_consts.end());
    std::vector<Term*> sc_vec(shared_consts.begin(), shared_consts.end());

    // Auto-compute shared vocabulary if caller omitted both lists
    if (sv_set.empty() && sc_set.empty()) {
        std::unordered_set<TermVariable*> va, vb;
        std::unordered_set<Term*, TermPtrHash, TermPtrEq> ca, cb;
        bool b1 = false, b2 = false, b3 = false;
        collect_symbols(formula_a, va, ca, b1, b2, b3);
        collect_symbols(formula_b, vb, cb, b1, b2, b3);
        for (TermVariable* v : va) {
            if (vb.count(v) && sv_set.insert(v).second) sv_vec.push_back(v);
        }
        for (Term* c : ca) {
            if (cb.count(c) && sc_set.insert(c).second) sc_vec.push_back(c);
        }
    }

    if (cfg.reverse_polarity) {
        res = run_mbi_single_direction(th, formula_b, formula_a, sv_set, sv_vec, sc_set, sc_vec, cfg, timeout);
        if (res.status == MbiStatus::INTERPOLATED && res.interpolant) {
            res.interpolant = th.mk_not(res.interpolant);
        }
    } else {
        res = run_mbi_single_direction(th, formula_a, formula_b, sv_set, sv_vec, sc_set, sc_vec, cfg, timeout);
    }

    if (cfg.verify_interpolant && res.status == MbiStatus::INTERPOLATED && res.interpolant) {
        if (!is_pure_shared(res.interpolant, sv_set, sc_set)) {
            res.status = MbiStatus::UNKNOWN;
            res.interpolant = nullptr;
            return res;
        }
        MbiWorker v1(th, timeout, cfg.sat_solver, false);
        Term* wa = v1.to_worker(formula_a);
        Term* wni = v1.to_worker(th.mk_not(res.interpolant));
        if (!wa || !wni) { res.status = MbiStatus::UNKNOWN; res.interpolant = nullptr; return res; }
        v1.solver->assert_term(wa);
        v1.solver->assert_term(wni);
        if (v1.solver->check_sat() != LBool::UNSAT) {
            res.status = MbiStatus::UNKNOWN;
            res.interpolant = nullptr;
            return res;
        }
        MbiWorker v2(th, timeout, cfg.sat_solver, false);
        Term* wi = v2.to_worker(res.interpolant);
        Term* wb = v2.to_worker(formula_b);
        if (!wi || !wb) { res.status = MbiStatus::UNKNOWN; res.interpolant = nullptr; return res; }
        v2.solver->assert_term(wi);
        v2.solver->assert_term(wb);
        if (v2.solver->check_sat() != LBool::UNSAT) {
            res.status = MbiStatus::UNKNOWN;
            res.interpolant = nullptr;
            return res;
        }
    }

    return res;
}

} // namespace helix::mbp
