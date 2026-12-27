#include "exists_forall/qsat_solver.hpp"

#include "logic/print_term.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"
#include "model/mbp/mbi.hpp"
#include "option/option_map.hpp"
#include "smtlib2/helix_solver.hpp"

#include <algorithm>
#include <sstream>
#include <unordered_set>

namespace helix::ef {

namespace {

class QsatNullLogger : public LogProxy {
public:
    void log(int, const std::string&) override {}
};

Term* strip_ann(Term* t) {
    while (t && t->is_annotated()) t = t->as_annot()->subterm();
    return t;
}

bool sort_supported_for_qsat(const Sort* s, bool& has_bv, bool& has_arith, bool& has_dt, bool& has_arr) {
    if (!s) return false;
    const Sort* rs = s->real_sort();
    if (rs->is_bool_sort()) return true;
    if (rs->is_int_sort() || rs->is_real_sort()) { has_arith = true; return true; }
    if (rs->is_bitvec_sort()) { has_bv = true; return true; }
    if (rs->is_array_sort()) {
        has_arr = true;
        return rs->num_args() == 2 &&
               sort_supported_for_qsat(rs->args()[0], has_bv, has_arith, has_dt, has_arr) &&
               sort_supported_for_qsat(rs->args()[1], has_bv, has_arith, has_dt, has_arr);
    }
    if (rs->symbol() && rs->symbol()->is_datatype()) {
        has_dt = true;
        return true;
    }
    return false;
}

bool term_has_quant(Term* root) {
    if (!root) return false;
    std::unordered_set<const Term*> vis;
    std::vector<Term*> stk{root};
    while (!stk.empty()) {
        Term* t = stk.back();
        stk.pop_back();
        if (!t || !vis.insert(t).second) continue;
        if (t->is_quantified()) return true;
        if (t->is_annotated()) stk.push_back(t->as_annot()->subterm());
        else if (t->is_let()) {
            for (Term* v : t->as_let()->values()) stk.push_back(v);
            stk.push_back(t->as_let()->subterm());
        } else if (t->is_application()) {
            for (Term* p : t->as_app()->parameters()) stk.push_back(p);
        }
    }
    return false;
}

// Check for unsupported constructs in the quantifier-free matrix (UF applied to bound vars,
// match/lambda, nonlinear arith on bound vars, FP/Strings/FF).
bool matrix_supported(Term* root,
                      const std::unordered_set<TermVariable*>& qvars,
                      std::vector<Term*>& out_free_consts,
                      std::unordered_set<Term*, TermPtrHash, TermPtrEq>& seen_free,
                      bool& has_bv, bool& has_arith, bool& has_dt, bool& has_arr) {
    std::unordered_set<const Term*> vis;
    std::vector<Term*> stk{root};
    while (!stk.empty()) {
        Term* t = stk.back();
        stk.pop_back();
        if (!t || !vis.insert(t).second) continue;
        if (t->is_quantified() || t->is_match() || t->is_lambda()) return false;
        if (t->sort()) {
            const Sort* rs = t->sort()->real_sort();
            if (rs->is_fp_sort() || rs->is_rm_sort() || rs->is_string_sort() ||
                rs->is_reglan_sort() || rs->is_finite_field_sort()) {
                return false;
            }
            if (rs->is_bitvec_sort()) has_bv = true;
            if (rs->is_int_sort() || rs->is_real_sort()) has_arith = true;
            if (rs->is_array_sort()) has_arr = true;
            if (rs->symbol() && rs->symbol()->is_datatype()) has_dt = true;
        }
        if (t->is_annotated()) {
            stk.push_back(t->as_annot()->subterm());
        } else if (t->is_let()) {
            return false; // Should already be unletted
        } else if (t->is_application()) {
            auto* app = t->as_app();
            FunctionSymbol* fn = app->function();
            if (app->num_params() == 0 && fn->is_uninterpreted() &&
                !fn->is_defined() && !fn->is_constructor() &&
                !fn->is_selector() && !fn->is_tester() && !fn->is_model_value()) {
                if (seen_free.insert(t).second) out_free_consts.push_back(t);
            } else if (app->num_params() > 0 && fn->is_uninterpreted() &&
                       !fn->is_defined() && !fn->is_constructor() &&
                       !fn->is_selector() && !fn->is_tester()) {
                // Disallow UF applied to quantified variables; ground UF terms over MBP-supported
                // sorts are Ackermannized into level-0 variables + congruence axioms below!
                for (TermVariable* fv : app->free_vars()) {
                    if (qvars.count(fv)) return false;
                }
                if (!sort_supported_for_qsat(app->sort(), has_bv, has_arith, has_dt, has_arr)) {
                    return false;
                }
                for (Term* p : app->parameters()) {
                    if (!sort_supported_for_qsat(p->sort(), has_bv, has_arith, has_dt, has_arr)) {
                        return false;
                    }
                }
            }
            // Disallow nonlinear multiplication/division on quantified arithmetic variables
            std::string_view nm = fn->name();
            if (nm == smtlib::MUL && t->sort()->is_numeric_sort()) {
                uint32_t non_const = 0;
                bool touches_q = false;
                for (Term* p : app->parameters()) {
                    if (!p->is_constant() &&
                        !(p->is_application() && p->as_app()->function()->name() == smtlib::MINUS &&
                          p->as_app()->num_params() == 1 && p->as_app()->param(0)->is_constant())) {
                        ++non_const;
                    }
                    for (TermVariable* fv : p->free_vars()) {
                        if (qvars.count(fv)) touches_q = true;
                    }
                }
                if (non_const >= 2 && touches_q) return false;
            }
            for (Term* p : app->parameters()) stk.push_back(p);
        }
    }
    return true;
}

// Self-contained Theory-to-Theory AST translator supporting all Helix sorts & datatypes.
class QsatTranslator {
public:
    QsatTranslator(Theory& src, Theory& dst) : src_(src), dst_(dst) {}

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

    void clone_declarations() {
        for (const auto& e : src_.declared_sorts()) {
            SortSymbol* ss = e.value;
            if (!ss || ss->is_internal()) continue;
            if (ss->is_datatype()) ensure_datatype_cloned(ss);
            else if (!dst_.lookup_sort_symbol(ss->name())) dst_.declare_sort(ss->name(), ss->num_params());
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
        for (Sort* a : rs->args()) args.push_back(translate_sort(a));
        return sort_map_[s] = dst_.get_sort(rs->name(), rs->indices(), args);
    }

    FunctionSymbol* translate_fun(FunctionSymbol* fn) {
        if (!fn) return nullptr;
        if (auto it = fun_map_.find(fn); it != fun_map_.end()) return it->second;
        std::vector<Sort*> ps;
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
                res = !res ? dst_.declare_fun(fn->name(), ps, ret)
                           : dst_.get_or_create_instantiated_fun(fn->name(), fn->indices(), ps, ret, fn->flags());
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
            if (ct->is_bitvec()) res = dst_.bitvec_const(ct->as_bigint(), ds->bitvec_width());
            else if (ct->is_string()) res = dst_.string_lit(ct->raw_string());
            else if (ct->is_numeral()) res = dst_.numeral(ct->as_bigint(), ds);
            else if (ct->is_decimal()) res = dst_.decimal(ct->raw_string());
            else res = dst_.constant(ct->rational(), ds);
            return term_map_[t] = res;
        }
        if (t->is_annotated()) return term_map_[t] = translate(t->as_annot()->subterm());
        if (t->is_let()) return translate(formula_unlet(t));
        if (t->is_application()) {
            auto* app = t->as_app();
            FunctionSymbol* fn = app->function();
            if (fn->is_defined() && fn->definition()) return translate(expand_definitions(src_, t));
            std::vector<Term*> args;
            args.reserve(app->num_params());
            for (Term* p : app->parameters()) args.push_back(translate(p));
            FunctionSymbol* df = translate_fun(fn);
            return term_map_[t] = (df ? dst_.term(df, args) : nullptr);
        }
        return nullptr;
    }

private:
    Theory& src_;
    Theory& dst_;
    std::unordered_map<SortSymbol*, SortSymbol*> sort_sym_map_;
    std::unordered_map<SortSymbol*, Sort*> sort_var_map_;
    std::unordered_map<Sort*, Sort*> sort_map_;
    std::unordered_map<FunctionSymbol*, FunctionSymbol*> fun_map_;
    std::unordered_map<TermVariable*, Term*> var_map_;
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> term_map_;
};

struct QsatLevelSolver {
    Theory& parent_th;
    TerminationRequest* term_req = nullptr;
    std::unique_ptr<QsatNullLogger> logger;
    std::unique_ptr<OptionMap> opts;
    std::unique_ptr<HelixSolver> solver;
    QsatTranslator to_w;
    QsatTranslator from_w;
    std::unordered_map<TermVariable*, Term*> var_to_sk;
    uint32_t sk_ctr = 0;

    QsatLevelSolver(Theory& pth, TerminationRequest* tr, const std::string& sat_solver, bool pure_bv)
        : parent_th(pth),
          term_req(tr),
          logger(std::make_unique<QsatNullLogger>()),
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
        to_w.clone_declarations();
    }

    void sync_cancel() {
        if (term_req && term_req->is_termination_requested()) {
            solver->request_cancel();
        }
    }

    Term* bind_var(TermVariable* v) {
        if (auto it = var_to_sk.find(v); it != var_to_sk.end()) return it->second;
        Sort* ws = to_w.translate_sort(v->sort());
        std::string nm = "@qs_v_" + std::to_string(sk_ctr++);
        FunctionSymbol* fs = solver->theory().declare_fun(nm, {}, ws);
        Term* sk = solver->theory().term(fs);
        var_to_sk[v] = sk;
        to_w.bind_var(v, sk);
        from_w.bind_const(sk, v);
        return sk;
    }

    Term* to_worker(Term* t) {
        if (!t) return nullptr;
        for (TermVariable* fv : t->free_vars()) bind_var(fv);
        return to_w.translate(t);
    }

    Term* eval_parent(Term* t) {
        Term* wt = to_worker(t);
        if (!wt) return nullptr;
        Term* arr[1] = {wt};
        auto vals = solver->get_value(arr);
        if (vals.empty() || !vals[0].value) return nullptr;
        return from_w.translate(vals[0].value);
    }
};

// Collect atomic subformulas of `root` and bucket each atom by its maximum variable level.
void collect_atoms_by_level(
    Theory& th,
    Term* root,
    const std::unordered_map<Term*, uint32_t, TermPtrHash, TermPtrEq>& sym_level,
    std::vector<std::vector<Term*>>& atoms_by_lvl,
    std::unordered_set<Term*, TermPtrHash, TermPtrEq>& seen_atoms) {
    if (!root) return;
    auto max_lvl_of = [&](Term* at) -> int {
        int ml = 0;
        std::unordered_set<const Term*> v2;
        std::vector<Term*> s2{at};
        while (!s2.empty()) {
            Term* cur = s2.back();
            s2.pop_back();
            if (!cur || !v2.insert(cur).second) continue;
            if (auto it = sym_level.find(cur); it != sym_level.end()) {
                if (static_cast<int>(it->second) > ml) ml = static_cast<int>(it->second);
            }
            if (cur->is_annotated()) s2.push_back(cur->as_annot()->subterm());
            else if (cur->is_application()) {
                for (Term* p : cur->as_app()->parameters()) s2.push_back(p);
            }
        }
        return ml;
    };

    std::unordered_set<const Term*> vis;
    std::vector<Term*> stk{root};
    while (!stk.empty()) {
        Term* t = stk.back();
        stk.pop_back();
        if (!t || !vis.insert(t).second) continue;
        if (t->is_annotated()) { stk.push_back(t->as_annot()->subterm()); continue; }
        if (t->is_variable() && t->sort()->is_bool_sort()) {
            if (seen_atoms.insert(t).second) {
                int ml = max_lvl_of(t);
                if (ml >= 0 && static_cast<size_t>(ml) < atoms_by_lvl.size() &&
                    atoms_by_lvl[ml].size() < 48u) {
                    atoms_by_lvl[ml].push_back(t);
                }
            }
            continue;
        }
        if (!t->is_application()) continue;
        auto* app = t->as_app();
        std::string_view nm = app->function()->name();
        if (t->sort()->is_bool_sort()) {
            if (nm == smtlib::AND || nm == smtlib::OR || nm == smtlib::NOT ||
                nm == smtlib::IMPLIES || nm == smtlib::XOR || nm == smtlib::ITE) {
                for (Term* p : app->parameters()) stk.push_back(p);
                continue;
            }
            if (nm == smtlib::EQUALS && app->num_params() == 2 &&
                app->param(0)->sort()->is_bool_sort()) {
                for (Term* p : app->parameters()) stk.push_back(p);
                continue;
            }
            if (t != th.true_term() && t != th.false_term() && seen_atoms.insert(t).second) {
                int ml = max_lvl_of(t);
                if (ml >= 0 && static_cast<size_t>(ml) < atoms_by_lvl.size() &&
                    atoms_by_lvl[ml].size() < 48u) {
                    atoms_by_lvl[ml].push_back(t);
                }
            }
        }
        for (Term* p : app->parameters()) stk.push_back(p);
    }
}

bool term_only_uses_levels_below(
    Term* root,
    uint32_t limit_lvl,
    const std::unordered_map<Term*, uint32_t, TermPtrHash, TermPtrEq>& sym_level) {
    if (!root) return false;
    std::unordered_set<const Term*> vis;
    std::vector<Term*> stk{root};
    while (!stk.empty()) {
        Term* t = stk.back();
        stk.pop_back();
        if (!t || !vis.insert(t).second) continue;
        if (auto it = sym_level.find(t); it != sym_level.end()) {
            if (it->second >= limit_lvl) return false;
        }
        if (t->is_quantified()) return false;
        if (t->is_annotated()) stk.push_back(t->as_annot()->subterm());
        else if (t->is_let()) {
            for (Term* v : t->as_let()->values()) stk.push_back(v);
            stk.push_back(t->as_let()->subterm());
        } else if (t->is_application()) {
            for (Term* p : t->as_app()->parameters()) stk.push_back(p);
        }
    }
    return true;
}

Term* mk_conj_clean(Theory& th, const std::vector<Term*>& lits) {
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

} // namespace

bool qsat_analyze(Theory& th, std::span<Term* const> assertions, QsatProblem& out_prob) {
    out_prob = QsatProblem{};
    if (assertions.empty()) return false;

    bool any_quant = false;
    std::vector<Term*> expanded;
    expanded.reserve(assertions.size());
    for (Term* a : assertions) {
        Term* e = expand_definitions(th, formula_unlet(a));
        if (!e) return false;
        if (term_has_quant(e)) any_quant = true;
        expanded.push_back(e);
    }
    if (!any_quant) return false;

    Term* root = expanded.size() == 1 ? expanded[0] : th.mk_and(expanded);

    // Step 1: NNF + alpha-renamed Prenex hoisting
    struct QEntry {
        bool is_exists;
        TermVariable* var;
    };
    std::vector<QEntry> prefix;
    uint32_t vctr = 0;

    auto hoist = [&](auto&& self, Term* raw, bool pos) -> Term* {
        Term* t = strip_ann(raw);
        if (!t) return nullptr;
        if (!term_has_quant(t)) {
            return pos ? t : th.mk_not(t);
        }
        if (t->is_quantified()) {
            auto* q = t->as_quant();
            bool eff_exists = pos ? q->is_exists() : q->is_forall();
            std::unordered_map<TermVariable*, Term*> ren;
            for (TermVariable* tv : q->variables()) {
                if (!sort_supported_for_qsat(tv->sort(), out_prob.has_bv, out_prob.has_arith,
                                             out_prob.has_dt, out_prob.has_array)) {
                    return nullptr;
                }
                TermVariable* fresh = th.create_fresh_term_variable(
                    "q_" + std::to_string(vctr++), tv->sort());
                ren[tv] = fresh;
                prefix.push_back(QEntry{eff_exists, fresh});
            }
            Term* sub = substitute_term(th, q->subformula(), ren);
            return self(self, sub, pos);
        }
        if (!t->is_application()) return nullptr;
        auto* app = t->as_app();
        std::string_view nm = app->function()->name();
        auto ps = app->parameters();

        if (nm == smtlib::NOT && ps.size() == 1) {
            return self(self, ps[0], !pos);
        }
        if (nm == smtlib::AND) {
            std::vector<Term*> kids;
            kids.reserve(ps.size());
            for (Term* p : ps) {
                Term* k = self(self, p, pos);
                if (!k) return nullptr;
                kids.push_back(k);
            }
            return pos ? th.mk_and(kids) : th.mk_or(kids);
        }
        if (nm == smtlib::OR) {
            std::vector<Term*> kids;
            kids.reserve(ps.size());
            for (Term* p : ps) {
                Term* k = self(self, p, pos);
                if (!k) return nullptr;
                kids.push_back(k);
            }
            return pos ? th.mk_or(kids) : th.mk_and(kids);
        }
        if (nm == smtlib::IMPLIES && ps.size() >= 2) {
            // (a_0 => a_1 => ... => a_n) <=> (!a_0 \/ !a_1 \/ ... \/ a_n)
            std::vector<Term*> kids;
            kids.reserve(ps.size());
            for (size_t i = 0; i + 1 < ps.size(); ++i) {
                Term* k = self(self, ps[i], !pos);
                if (!k) return nullptr;
                kids.push_back(k);
            }
            Term* last = self(self, ps.back(), pos);
            if (!last) return nullptr;
            kids.push_back(last);
            return pos ? th.mk_or(kids) : th.mk_and(kids);
        }
        if (nm == smtlib::EQUALS && ps.size() == 2 && ps[0]->sort()->is_bool_sort()) {
            // (a <=> b) <=> (a => b) /\ (b => a)
            Term* a_imp_b = th.mk_implies(ps[0], ps[1]);
            Term* b_imp_a = th.mk_implies(ps[1], ps[0]);
            return self(self, th.mk_and(a_imp_b, b_imp_a), pos);
        }
        if (nm == smtlib::XOR && ps.size() == 2) {
            Term* eq = th.mk_eq(ps[0], ps[1]);
            return self(self, eq, !pos);
        }
        if (nm == smtlib::ITE && ps.size() == 3 && t->sort()->is_bool_sort()) {
            Term* b1 = th.mk_implies(ps[0], ps[1]);
            Term* b2 = th.mk_implies(th.mk_not(ps[0]), ps[2]);
            return self(self, th.mk_and(b1, b2), pos);
        }
        // Quantifier inside a non-boolean theory term (unsupported for prenex hoisting)
        return nullptr;
    };

    Term* matrix = hoist(hoist, root, true);
    if (!matrix || prefix.empty()) return false;

    std::unordered_set<TermVariable*> qvar_set;
    for (const QEntry& qe : prefix) qvar_set.insert(qe.var);

    std::vector<Term*> free_consts;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_free;
    if (!matrix_supported(matrix, qvar_set, free_consts, seen_free,
                          out_prob.has_bv, out_prob.has_arith, out_prob.has_dt, out_prob.has_array)) {
        return false;
    }

    // Step 2: Bottom-up Ackermannization of any ground n-ary UF applications (e.g. `f(a)`, `f(g(a))`).
    // Replaces each distinct ground UF app with a fresh level-0 TermVariable* and records pairwise
    // congruence axioms `(and (= a1 b1) ...) => (= v_a v_b)` on `out_prob.level0_axioms`.
    std::vector<TermVariable*> ack_level0_vars;
    {
        std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> memo;
        std::unordered_map<FunctionSymbol*, std::vector<size_t>> by_fn;
        uint32_t ack_ctr = 0;
        bool ack_overflow = false;

        auto ack_rewrite = [&](auto&& self, Term* raw) -> Term* {
            if (!raw || ack_overflow) return nullptr;
            if (auto it = memo.find(raw); it != memo.end()) return it->second;
            if (raw->is_annotated()) return memo[raw] = self(self, raw->as_annot()->subterm());
            if (!raw->is_application()) return memo[raw] = raw;

            auto* app = raw->as_app();
            FunctionSymbol* fn = app->function();
            std::vector<Term*> new_args;
            new_args.reserve(app->num_params());
            bool changed = false;
            for (Term* p : app->parameters()) {
                Term* np = self(self, p);
                if (!np) return nullptr;
                if (np != p) changed = true;
                new_args.push_back(np);
            }

            if (app->num_params() > 0 && fn->is_uninterpreted() &&
                !fn->is_defined() && !fn->is_constructor() &&
                !fn->is_selector() && !fn->is_tester() && !fn->is_model_value()) {
                auto& bucket = by_fn[fn];
                for (size_t ei : bucket) {
                    if (out_prob.ack_entries[ei].ack_args == new_args) {
                        return memo[raw] = out_prob.ack_entries[ei].ack_var;
                    }
                }
                if (bucket.size() >= 24u) {
                    ack_overflow = true;
                    return nullptr;
                }
                TermVariable* av = th.create_fresh_term_variable(
                    "ack_" + std::to_string(ack_ctr++), app->sort());
                size_t ei = out_prob.ack_entries.size();
                out_prob.ack_entries.push_back(QsatAckEntry{fn, std::move(new_args), av, raw});
                bucket.push_back(ei);
                ack_level0_vars.push_back(av);
                return memo[raw] = av;
            }

            Term* res = changed ? th.term(fn, new_args) : raw;
            return memo[raw] = res;
        };

        Term* ack_mat = ack_rewrite(ack_rewrite, matrix);
        if (ack_overflow || !ack_mat) return false;
        matrix = ack_mat;

        for (const auto& [fn, idxs] : by_fn) {
            for (size_t i = 0; i < idxs.size(); ++i) {
                for (size_t j = i + 1; j < idxs.size(); ++j) {
                    const auto& ei = out_prob.ack_entries[idxs[i]];
                    const auto& ej = out_prob.ack_entries[idxs[j]];
                    std::vector<Term*> eqs;
                    eqs.reserve(ei.ack_args.size());
                    for (size_t k = 0; k < ei.ack_args.size(); ++k) {
                        eqs.push_back(th.mk_eq(ei.ack_args[k], ej.ack_args[k]));
                    }
                    Term* lhs = mk_conj_clean(th, eqs);
                    Term* rhs = th.mk_eq(ei.ack_var, ej.ack_var);
                    out_prob.level0_axioms.push_back(th.mk_implies(lhs, rhs));
                }
            }
        }
    }

    // Build strictly alternating blocks starting at level 0 = Existential
    out_prob.blocks.clear();
    out_prob.blocks.push_back(QsatBlock{/*is_exists=*/true, std::move(ack_level0_vars), std::move(free_consts)});
    for (const QEntry& qe : prefix) {
        if (out_prob.blocks.back().is_exists == qe.is_exists) {
            out_prob.blocks.back().bound_vars.push_back(qe.var);
        } else {
            QsatBlock nb;
            nb.is_exists = qe.is_exists;
            nb.bound_vars.push_back(qe.var);
            out_prob.blocks.push_back(std::move(nb));
        }
    }

    // Require at least one universal block (K >= 2); purely existential formulas go to QF CDCL(T).
    if (out_prob.blocks.size() < 2u) return false;

    // If arrays appear, reject formulas where a quantified index is strictly deeper than the
    // array it accesses (e.g. `forall i. P(select(a, i))` with outer array `a`): QF Array MBP
    // eliminates array variables, not index variables inside an outer array — defer to E-matching!
    if (out_prob.has_array) {
        std::unordered_map<Term*, uint32_t, TermPtrHash, TermPtrEq> slvl;
        for (Term* fc : out_prob.blocks[0].free_consts) slvl[fc] = 0u;
        for (size_t i = 0; i < out_prob.blocks.size(); ++i) {
            for (TermVariable* tv : out_prob.blocks[i].bound_vars) {
                slvl[tv] = static_cast<uint32_t>(i);
            }
        }
        auto max_lvl = [&](Term* sub) -> uint32_t {
            uint32_t ml = 0;
            std::unordered_set<const Term*> v2;
            std::vector<Term*> s2{sub};
            while (!s2.empty()) {
                Term* c = s2.back();
                s2.pop_back();
                if (!c || !v2.insert(c).second) continue;
                if (auto it = slvl.find(c); it != slvl.end() && it->second > ml) ml = it->second;
                if (c->is_annotated()) s2.push_back(c->as_annot()->subterm());
                else if (c->is_application()) {
                    for (Term* p : c->as_app()->parameters()) s2.push_back(p);
                }
            }
            return ml;
        };
        std::unordered_set<const Term*> vis;
        std::vector<Term*> stk{matrix};
        while (!stk.empty()) {
            Term* cur = stk.back();
            stk.pop_back();
            if (!cur || !vis.insert(cur).second) continue;
            if (cur->is_annotated()) { stk.push_back(cur->as_annot()->subterm()); continue; }
            if (cur->is_application()) {
                auto* app = cur->as_app();
                std::string_view nm = app->function()->name();
                if ((nm == smtlib::SELECT && app->num_params() == 2) ||
                    (nm == smtlib::STORE && app->num_params() == 3)) {
                    if (max_lvl(app->param(1)) > max_lvl(app->param(0))) {
                        return false;
                    }
                }
                for (Term* p : app->parameters()) stk.push_back(p);
            }
        }
    }

    out_prob.matrix = matrix;
    return true;
}

QsatSolver::QsatSolver(Theory& th, LogProxy& logger, TerminationRequest* term_req)
    : th_(th), logger_(logger), term_req_(term_req) {}

bool QsatSolver::can_handle(const Theory& th) {
    if (!th.has_logic()) return false;
    const std::string& nm = th.logic().name();
    return nm == "LRA" || nm == "LIA" || nm == "LIRA" || nm == "BV" ||
           nm == "UFLRA" || nm == "UFLIA" || nm == "AUFLIA" || nm == "AUFLIRA" ||
           nm == "ABV" || nm == "ALL";
}

void QsatSolver::reset() {
    model_vals_.clear();
    orig_free_order_.clear();
    ack_fn_models_.clear();
}

QsatResult QsatSolver::solve(std::span<Term* const> assertions,
                             uint32_t max_iters,
                             const std::string& sat_solver) {
    reset();
    QsatProblem prob;
    if (!qsat_analyze(th_, assertions, prob)) {
        return QsatResult::UNSUPPORTED;
    }

    const size_t K = prob.blocks.size();
    orig_free_order_ = prob.blocks[0].free_consts;

    // Map every level symbol (bound TermVariable* or level-0 free const Term*) to its block level
    std::unordered_map<Term*, uint32_t, TermPtrHash, TermPtrEq> sym_level;
    std::vector<std::vector<Term*>> level_syms(K);
    for (Term* fc : prob.blocks[0].free_consts) {
        sym_level[fc] = 0u;
        level_syms[0].push_back(fc);
    }
    for (size_t i = 0; i < K; ++i) {
        for (TermVariable* tv : prob.blocks[i].bound_vars) {
            sym_level[tv] = static_cast<uint32_t>(i);
            level_syms[i].push_back(tv);
        }
    }

    const bool pure_bv = prob.has_bv && !prob.has_arith && !prob.has_dt && !prob.has_array;
    Term* pos_goal = prob.matrix;
    Term* neg_goal = th_.mk_not(prob.matrix);

    std::vector<std::unique_ptr<QsatLevelSolver>> solvers;
    std::vector<std::vector<Term*>> level_assertions(K);
    solvers.reserve(K);
    for (size_t i = 0; i < K; ++i) {
        auto ls = std::make_unique<QsatLevelSolver>(th_, term_req_, sat_solver, pure_bv);
        Term* g = (i % 2 == 0) ? pos_goal : neg_goal;
        Term* wg = ls->to_worker(g);
        if (!wg) return QsatResult::UNSUPPORTED;
        ls->solver->assert_term(wg);
        level_assertions[i].push_back(g);
        if (i == 0) {
            for (Term* ax : prob.level0_axioms) {
                Term* wax = ls->to_worker(ax);
                if (!wax) return QsatResult::UNSUPPORTED;
                ls->solver->assert_term(wax);
                level_assertions[0].push_back(ax);
            }
        }
        solvers.push_back(std::move(ls));
    }

    // Track atoms bucketed by max level for symbolic UNSAT-core learning
    std::vector<std::vector<Term*>> atoms_by_lvl(K);
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_atoms;
    collect_atoms_by_level(th_, prob.matrix, sym_level, atoms_by_lvl, seen_atoms);

    // Concrete valuation stack per level
    std::vector<std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq>> level_vals(K);
    // Dedicated evaluator worker for evaluating symbolic atoms over concrete point maps
    auto eval_under_current = [&](size_t upto_lvl, QsatLevelSolver& active_solver) -> mbp::EvalFn {
        // Combine all concrete values chosen on levels 0..upto_lvl (falling back to active_solver's model)
        return [&, upto_lvl](Term* t) -> Term* {
            if (!t) return nullptr;
            for (size_t li = 0; li <= upto_lvl && li < K; ++li) {
                if (auto it = level_vals[li].find(t); it != level_vals[li].end()) {
                    return it->second;
                }
            }
            return active_solver.eval_parent(t);
        };
    };

    size_t lvl = 0;
    uint32_t consec_point_fallbacks = 0;
    for (uint32_t iter = 0; iter < max_iters; ++iter) {
        if (term_req_ && term_req_->is_termination_requested()) {
            return QsatResult::UNKNOWN;
        }
        QsatLevelSolver& cur = *solvers[lvl];
        cur.sync_cancel();

        // Build point assumptions for levels 0 .. lvl-1
        std::vector<Term*> point_eqs;
        std::vector<Term*> sym_lits;
        if (lvl > 0) {
            for (size_t li = 0; li < lvl; ++li) {
                for (Term* s : level_syms[li]) {
                    auto it = level_vals[li].find(s);
                    if (it != level_vals[li].end() && it->second) {
                        point_eqs.push_back(th_.mk_eq(s, it->second));
                    }
                }
            }
            // Also gather model-true symbolic atoms over levels < lvl (for general symbolic cores!)
            if (lvl >= 2) {
                // Evaluate atoms using parent level's solver (whose model produced level_vals[lvl-1]!)
                QsatLevelSolver& prev_s = *solvers[lvl - 1];
                for (size_t li = 0; li < lvl; ++li) {
                    for (Term* at : atoms_by_lvl[li]) {
                        if (sym_lits.size() >= 48u) break;
                        Term* v = prev_s.eval_parent(at);
                        if (v == th_.true_term()) sym_lits.push_back(at);
                        else if (v == th_.false_term()) sym_lits.push_back(th_.mk_not(at));
                    }
                }
            }
        }

        // Check satisfiability of solvers[lvl]:
        //   - At lvl >= 2: first probe symbolic atoms alone if non-empty; if UNSAT, we get a pure
        //     symbolic core without any point equalities! Otherwise pin exact point_eqs (+ sym_lits).
        LBool st = LBool::UNKNOWN;
        std::vector<Term*> used_assumps;
        std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> w_to_orig;
        bool symbolic_only_unsat = false;

        auto run_check = [&](const std::vector<Term*>& orig_lits) -> LBool {
            used_assumps.clear();
            w_to_orig.clear();
            for (Term* l : orig_lits) {
                Term* wl = cur.to_worker(l);
                if (wl && w_to_orig.emplace(wl, l).second) {
                    used_assumps.push_back(wl);
                }
            }
            cur.sync_cancel();
            return used_assumps.empty() ? cur.solver->check_sat()
                                        : cur.solver->check_sat_assuming(used_assumps);
        };

        if (lvl >= 2 && !sym_lits.empty()) {
            LBool rs = run_check(sym_lits);
            if (rs == LBool::UNSAT) {
                st = LBool::UNSAT;
                symbolic_only_unsat = true;
            }
        }
        if (!symbolic_only_unsat) {
            std::vector<Term*> combined;
            combined.reserve(sym_lits.size() + point_eqs.size());
            // Put symbolic atoms first so UNSAT core prefers general atoms over point equalities
            for (Term* sl : sym_lits) combined.push_back(sl);
            for (Term* pe : point_eqs) combined.push_back(pe);
            st = run_check(combined);
        }

        if (st == LBool::UNKNOWN) {
            return QsatResult::UNKNOWN;
        }

        if (st == LBool::SAT) {
            // Record concrete valuation for all variables on levels 0..lvl (levels < lvl are pinned)
            level_vals[lvl].clear();
            for (Term* s : level_syms[lvl]) {
                Term* v = cur.eval_parent(s);
                if (!v || !v->free_vars().empty()) return QsatResult::UNKNOWN;
                level_vals[lvl][s] = v;
            }

            if (lvl + 1 < K) {
                ++lvl;
                continue;
            }

            // Leaf win at lvl == K - 1!
            // Project away level_syms[lvl] from goal_p using MBP to learn a winning region for player p,
            // then assert !G into solvers[lvl - 1] and backtrack to lvl - 1.
            Term* leaf_goal = (lvl % 2 == 0) ? pos_goal : neg_goal;
            std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> eval_cache;
            mbp::EvalFn leaf_eval = [&](Term* t) -> Term* {
                if (!t) return nullptr;
                if (auto it = eval_cache.find(t); it != eval_cache.end()) return it->second;
                Term* v = cur.eval_parent(t);
                eval_cache[t] = v;
                return v;
            };

            Term* proj = nullptr;
            try {
                Term* goal_arr[1] = {leaf_goal};
                Term* mp = mbp::generalize_model(
                    th_, leaf_eval, goal_arr, level_syms[lvl], mbp::GenMode::PROJ_LOCAL, 8);
                if (mp && mp != th_.false_term() &&
                    term_only_uses_levels_below(mp, static_cast<uint32_t>(lvl), sym_level)) {
                    proj = mp;
                }
            } catch (...) {
                proj = nullptr;
            }
            if (!proj) {
                // Sound fallback: block exact current point on levels < lvl
                if (++consec_point_fallbacks >= 16u) return QsatResult::UNKNOWN;
                proj = mk_conj_clean(th_, point_eqs);
            } else {
                consec_point_fallbacks = 0;
            }

            Term* blk = th_.mk_not(proj);
            Term* wblk = solvers[lvl - 1]->to_worker(blk);
            if (!wblk) return QsatResult::UNKNOWN;
            solvers[lvl - 1]->solver->assert_term(wblk);
            level_assertions[lvl - 1].push_back(blk);
            collect_atoms_by_level(th_, proj, sym_level, atoms_by_lvl, seen_atoms);
            lvl = lvl - 1;
            continue;
        }

        // st == LBool::UNSAT: current player at `lvl` lost from `(v_0, ..., v_{lvl-1})`!
        if (lvl == 0) {
            return QsatResult::UNSAT;
        }
        if (lvl == 1) {
            // Universal player has NO counterexample to level-0 choice -> SAT!
            model_vals_.clear();
            ack_fn_models_.clear();
            for (Term* fc : orig_free_order_) {
                if (auto it = level_vals[0].find(fc); it != level_vals[0].end()) {
                    model_vals_[fc] = it->second;
                }
            }
            if (!prob.ack_entries.empty()) {
                std::unordered_map<FunctionSymbol*, size_t> fn_to_idx;
                for (const QsatAckEntry& ae : prob.ack_entries) {
                    auto vit = level_vals[0].find(ae.ack_var);
                    if (vit == level_vals[0].end() || !vit->second) continue;
                    Term* ret_v = vit->second;
                    if (ae.orig_app) model_vals_[ae.orig_app] = ret_v;
                    std::vector<Term*> arg_vs;
                    arg_vs.reserve(ae.ack_args.size());
                    bool ok = true;
                    for (Term* a : ae.ack_args) {
                        Term* av = solvers[0]->eval_parent(a);
                        if (!av || !av->free_vars().empty()) { ok = false; break; }
                        arg_vs.push_back(av);
                    }
                    if (!ok) continue;
                    auto [fit, ins] = fn_to_idx.emplace(ae.fn, ack_fn_models_.size());
                    if (ins) ack_fn_models_.push_back(AckFnModel{ae.fn, {}});
                    auto& entries = ack_fn_models_[fit->second].entries;
                    bool dup = false;
                    for (const auto& [ea, _] : entries) {
                        if (ea == arg_vs) { dup = true; break; }
                    }
                    if (!dup) entries.emplace_back(std::move(arg_vs), ret_v);
                }
            }
            return QsatResult::SAT;
        }

        // lvl >= 2: extract UNSAT core U over levels < lvl, shrink point equalities, then project
        // away level_syms[lvl - 1] via MBP to learn blocking lemma !G for solvers[lvl - 2]!
        std::vector<Term*> core_w;
        if (!used_assumps.empty()) {
            auto raw_core = cur.solver->get_unsat_assumptions();
            for (Term* wc : raw_core) {
                if (w_to_orig.count(wc)) core_w.push_back(wc);
            }
        }

        // 1-pass greedy minimization: prefer dropping point equalities first so core stays general!
        if (core_w.size() >= 2 && core_w.size() <= 16u && !symbolic_only_unsat) {
            std::unordered_set<Term*, TermPtrHash, TermPtrEq> pt_set(point_eqs.begin(), point_eqs.end());
            // Sort so point equalities are tested for dropping first
            std::stable_sort(core_w.begin(), core_w.end(), [&](Term* a, Term* b) {
                bool pa = pt_set.count(w_to_orig[a]) > 0;
                bool pb = pt_set.count(w_to_orig[b]) > 0;
                return pa > pb;
            });
            for (size_t i = 0; i < core_w.size();) {
                if (term_req_ && term_req_->is_termination_requested()) break;
                std::vector<Term*> trial;
                trial.reserve(core_w.size() - 1);
                for (size_t j = 0; j < core_w.size(); ++j) {
                    if (j != i) trial.push_back(core_w[j]);
                }
                cur.sync_cancel();
                LBool tr = trial.empty() ? cur.solver->check_sat()
                                         : cur.solver->check_sat_assuming(trial);
                if (tr == LBool::UNSAT) {
                    core_w.erase(core_w.begin() + static_cast<ptrdiff_t>(i));
                } else {
                    ++i;
                }
            }
        }

        std::vector<Term*> core_lits;
        core_lits.reserve(core_w.size());
        for (Term* wc : core_w) core_lits.push_back(w_to_orig[wc]);

        // If the UNSAT core still depends on concrete point equalities (because existing
        // symbolic atoms weren't expressive enough to witness why solvers[lvl] is UNSAT),
        // generalize `core_lits` into a symbolic interpolant I(V_{<lvl}) via reverse-polarity
        // Model-Based Interpolation (MBI) between `core_lits` and `level_assertions[lvl]`!
        if (!symbolic_only_unsat && !core_lits.empty()) {
            std::unordered_set<Term*, TermPtrHash, TermPtrEq> pt_set(point_eqs.begin(), point_eqs.end());
            bool has_pt = false;
            for (Term* cl : core_lits) {
                if (pt_set.count(cl)) { has_pt = true; break; }
            }
            if (has_pt) {
                std::vector<TermVariable*> sh_vars;
                std::vector<Term*> sh_consts;
                for (size_t li = 0; li < lvl; ++li) {
                    for (Term* s : level_syms[li]) {
                        if (s->is_variable()) sh_vars.push_back(s->as_var());
                        else sh_consts.push_back(s);
                    }
                }
                Term* fa = mk_conj_clean(th_, core_lits);
                Term* fb = mk_conj_clean(th_, level_assertions[lvl]);
                mbp::MbiConfig mcfg;
                mcfg.max_iters = 16;
                mcfg.max_disjuncts = 8;
                mcfg.reverse_polarity = true;
                mcfg.use_dual_implicant = true;
                mcfg.sat_solver = sat_solver;
                auto mres = mbp::compute_mbi_interpolant(
                    th_, fa, fb, sh_vars, sh_consts, mcfg,
                    dynamic_cast<const TimeoutHandler*>(term_req_));
                if (mres.status == mbp::MbiStatus::INTERPOLATED &&
                    mres.interpolant && mres.interpolant != th_.false_term() &&
                    term_only_uses_levels_below(mres.interpolant, static_cast<uint32_t>(lvl), sym_level)) {
                    core_lits.clear();
                    if (mres.interpolant != th_.true_term()) {
                        std::function<void(Term*)> flat = [&](Term* t) {
                            if (!t || t == th_.true_term()) return;
                            while (t->is_annotated()) t = t->as_annot()->subterm();
                            if (t->is_application() && t->as_app()->function()->name() == smtlib::AND) {
                                for (Term* p : t->as_app()->parameters()) flat(p);
                                return;
                            }
                            core_lits.push_back(t);
                        };
                        flat(mres.interpolant);
                        collect_atoms_by_level(th_, mres.interpolant, sym_level, atoms_by_lvl, seen_atoms);
                    }
                }
            }
        }

        // Project away level `lvl - 1` from `core_lits` using solvers[lvl - 1]'s model!
        Term* proj = nullptr;
        if (core_lits.empty()) {
            proj = th_.true_term();
        } else if (term_only_uses_levels_below(mk_conj_clean(th_, core_lits),
                                               static_cast<uint32_t>(lvl - 1), sym_level)) {
            proj = mk_conj_clean(th_, core_lits);
        } else {
            QsatLevelSolver& prev_s = *solvers[lvl - 1];
            std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> pcache;
            mbp::EvalFn prev_eval = [&](Term* t) -> Term* {
                if (!t) return nullptr;
                if (auto it = pcache.find(t); it != pcache.end()) return it->second;
                Term* v = eval_under_current(lvl - 1, prev_s)(t);
                pcache[t] = v;
                return v;
            };
            try {
                Term* mp = mbp::generalize_model(
                    th_, prev_eval, core_lits, level_syms[lvl - 1], mbp::GenMode::PROJ_LOCAL, 8);
                if (mp && mp != th_.false_term() &&
                    term_only_uses_levels_below(mp, static_cast<uint32_t>(lvl - 1), sym_level)) {
                    proj = mp;
                }
            } catch (...) {
                proj = nullptr;
            }
            if (!proj) {
                // Sound fallback: block exact current point on levels <= lvl - 2
                if (++consec_point_fallbacks >= 16u) return QsatResult::UNKNOWN;
                std::vector<Term*> fallback_eqs;
                for (size_t li = 0; li + 1 < lvl; ++li) {
                    for (Term* s : level_syms[li]) {
                        auto it = level_vals[li].find(s);
                        if (it != level_vals[li].end() && it->second) {
                            fallback_eqs.push_back(th_.mk_eq(s, it->second));
                        }
                    }
                }
                proj = mk_conj_clean(th_, fallback_eqs);
            } else {
                consec_point_fallbacks = 0;
            }
        }

        Term* blk = th_.mk_not(proj);
        Term* wblk = solvers[lvl - 2]->to_worker(blk);
        if (!wblk) return QsatResult::UNKNOWN;
        solvers[lvl - 2]->solver->assert_term(wblk);
        level_assertions[lvl - 2].push_back(blk);
        collect_atoms_by_level(th_, proj, sym_level, atoms_by_lvl, seen_atoms);
        lvl = lvl - 2;
    }

    return QsatResult::UNKNOWN;
}

Term* QsatSolver::evaluate(Term* t) const {
    if (!t) return th_.false_term();
    if (auto it = model_vals_.find(t); it != model_vals_.end()) return it->second;
    return t;
}

std::string QsatSolver::format_model() const {
    std::ostringstream oss;
    oss << "(\n";
    for (Term* fc : orig_free_order_) {
        auto it = model_vals_.find(fc);
        if (it == model_vals_.end() || !it->second) continue;
        if (!fc->is_application()) continue;
        FunctionSymbol* fn = fc->as_app()->function();
        oss << "  (define-fun " << print_term::quote_identifier(fn->name())
            << " () " << fn->return_sort()->to_string() << "\n    "
            << print_term::format_term(it->second, false) << ")\n";
    }
    for (const AckFnModel& fm : ack_fn_models_) {
        if (!fm.fn || fm.entries.empty()) continue;
        oss << "  (define-fun " << print_term::quote_identifier(fm.fn->name()) << " (";
        const auto& ps = fm.fn->param_sorts();
        for (size_t i = 0; i < ps.size(); ++i) {
            if (i > 0) oss << " ";
            oss << "(x!" << i << " " << ps[i]->to_string() << ")";
        }
        oss << ") " << fm.fn->return_sort()->to_string() << "\n    ";
        // Build right-nested ITE chain ending in the last entry's return value as default
        for (size_t i = 0; i + 1 < fm.entries.size(); ++i) {
            const auto& [args, ret] = fm.entries[i];
            oss << "(ite ";
            if (args.size() == 1) {
                oss << "(= x!0 " << print_term::format_term(args[0], false) << ")";
            } else {
                oss << "(and";
                for (size_t k = 0; k < args.size(); ++k) {
                    oss << " (= x!" << k << " " << print_term::format_term(args[k], false) << ")";
                }
                oss << ")";
            }
            oss << " " << print_term::format_term(ret, false) << " ";
        }
        oss << print_term::format_term(fm.entries.back().second, false);
        for (size_t i = 0; i + 1 < fm.entries.size(); ++i) oss << ")";
        oss << ")\n";
    }
    oss << ")";
    return oss.str();
}

} // namespace helix::ef
