#include "opt/opt_context.hpp"
#include "logic/exceptions.hpp"
#include "logic/print_term.hpp"
#include "logic/smtlib_constants.hpp"
#include "model/mbp/lra_qe.hpp"

#include <chrono>
#include <sstream>
#include <unordered_set>

namespace helix::opt {

namespace {

// Memoized deep translator between two independent Theory arenas (used internally by
// OptContext to isolate each worker HelixSolver without depending on helix_api).
class OptTranslator {
public:
    OptTranslator(Theory& src, Theory& dst) : src_(src), dst_(dst) {}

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
            Sort* ds = dst_.get_array_sort(translate_sort(rs->args()[0]), translate_sort(rs->args()[1]));
            return sort_map_[s] = ds;
        }
        if (rs->symbol()->is_datatype()) {
            ensure_datatype(rs->symbol());
        } else if (!rs->symbol()->is_internal() && !dst_.lookup_sort_symbol(rs->name())) {
            dst_.declare_sort(rs->name(), rs->num_args());
        }
        std::vector<Sort*> args;
        args.reserve(rs->num_args());
        for (Sort* a : rs->args()) args.push_back(translate_sort(a));
        return sort_map_[s] = dst_.get_sort(rs->name(), rs->indices(), args);
    }

    FunctionSymbol* translate_fun(FunctionSymbol* f) {
        if (!f) return nullptr;
        if (auto it = fun_map_.find(f); it != fun_map_.end()) return it->second;
        std::vector<Sort*> ps;
        ps.reserve(f->num_params());
        for (Sort* s : f->param_sorts()) ps.push_back(translate_sort(s));
        Sort* ret = translate_sort(f->return_sort());

        FunctionSymbol* res = nullptr;
        if (f->is_model_value()) {
            res = dst_.get_or_create_model_value(f->name(), ret);
        } else if (f->is_constructor() || f->is_selector() || f->is_tester()) {
            for (Sort* s : f->param_sorts()) (void)translate_sort(s);
            (void)translate_sort(f->return_sort());
            res = dst_.get_function_with_result(f->name(), f->indices(), ret, ps);
        } else if (!f->is_intern()) {
            res = dst_.lookup_declared_fun(f->name());
            if (!res) {
                if (f->is_defined()) {
                    std::vector<TermVariable*> dvars, prev;
                    dvars.reserve(f->definition_vars().size());
                    prev.reserve(f->definition_vars().size());
                    for (TermVariable* v : f->definition_vars()) {
                        auto pit = var_map_.find(v);
                        prev.push_back(pit != var_map_.end() ? pit->second : nullptr);
                        TermVariable* nv = dst_.create_term_variable(v->name(), translate_sort(v->sort()));
                        var_map_[v] = nv;
                        dvars.push_back(nv);
                    }
                    Term* body = translate_term(f->definition());
                    for (size_t i = 0; i < f->definition_vars().size(); ++i) {
                        if (prev[i]) var_map_[f->definition_vars()[i]] = prev[i];
                        else var_map_.erase(f->definition_vars()[i]);
                    }
                    res = dst_.define_fun(f->name(), dvars, ret, body);
                } else {
                    res = dst_.declare_fun(f->name(), ps, ret);
                }
            }
        } else if (f->is_uninterpreted_internal()) {
            res = dst_.get_or_create_instantiated_fun(f->name(), f->indices(), ps, ret, f->flags());
        } else {
            try {
                res = dst_.get_function_with_result(f->name(), f->indices(), ret, ps);
            } catch (const SMTLIBException&) {
                res = dst_.get_or_create_instantiated_fun(f->name(), f->indices(), ps, ret, f->flags());
            }
        }
        fun_map_[f] = res;
        return res;
    }

    Term* translate_term(Term* t) {
        if (!t) return nullptr;
        if (var_map_.empty()) {
            if (auto it = term_map_.find(t); it != term_map_.end()) return it->second;
        }
        Term* res = nullptr;
        switch (t->kind()) {
            case TermKind::Variable: {
                auto* tv = t->as_var();
                if (auto vit = var_map_.find(tv); vit != var_map_.end()) {
                    res = vit->second;
                } else {
                    TermVariable* nv = dst_.create_term_variable(tv->name(), translate_sort(tv->sort()));
                    var_map_[tv] = nv;
                    res = nv;
                }
                break;
            }
            case TermKind::Constant: {
                auto* ct = t->as_const();
                Sort* ds = translate_sort(ct->sort());
                if (ct->is_bitvec()) res = dst_.bitvec_const(ct->as_bigint(), ds->bitvec_width());
                else if (ct->is_fp()) res = dst_.fp_const(ct->as_bigint(), ds->fp_exp_width(), ds->fp_sig_width());
                else if (ct->is_finite_field()) res = dst_.ff_const(ct->as_bigint(), ds->ff_order());
                else if (ct->is_string()) res = dst_.string_lit(ct->raw_string());
                else if (ct->is_numeral()) res = dst_.numeral(ct->as_bigint(), ds);
                else if (ct->is_decimal()) res = dst_.decimal(ct->raw_string());
                else res = dst_.constant(ct->rational(), ds);
                break;
            }
            case TermKind::Application: {
                auto* app = t->as_app();
                FunctionSymbol* df = translate_fun(app->function());
                std::vector<Term*> args;
                args.reserve(app->num_params());
                for (Term* p : app->parameters()) args.push_back(translate_term(p));
                res = dst_.term(df, args);
                break;
            }
            case TermKind::Let: {
                auto* lt = t->as_let();
                std::vector<Term*> vals;
                vals.reserve(lt->values().size());
                for (Term* v : lt->values()) vals.push_back(translate_term(v));
                std::vector<TermVariable*> nvars, prev;
                for (TermVariable* v : lt->variables()) {
                    auto pit = var_map_.find(v);
                    prev.push_back(pit != var_map_.end() ? pit->second : nullptr);
                    TermVariable* nv = dst_.create_term_variable(v->name(), translate_sort(v->sort()));
                    var_map_[v] = nv;
                    nvars.push_back(nv);
                }
                Term* sub = translate_term(lt->subterm());
                for (size_t i = 0; i < lt->variables().size(); ++i) {
                    if (prev[i]) var_map_[lt->variables()[i]] = prev[i];
                    else var_map_.erase(lt->variables()[i]);
                }
                res = dst_.let(nvars, vals, sub);
                break;
            }
            case TermKind::Quantified: {
                auto* q = t->as_quant();
                std::vector<TermVariable*> nvars, prev;
                for (TermVariable* v : q->variables()) {
                    auto pit = var_map_.find(v);
                    prev.push_back(pit != var_map_.end() ? pit->second : nullptr);
                    TermVariable* nv = dst_.create_term_variable(v->name(), translate_sort(v->sort()));
                    var_map_[v] = nv;
                    nvars.push_back(nv);
                }
                Term* body = translate_term(q->subformula());
                for (size_t i = 0; i < q->variables().size(); ++i) {
                    if (prev[i]) var_map_[q->variables()[i]] = prev[i];
                    else var_map_.erase(q->variables()[i]);
                }
                res = dst_.quantified_formula(q->quantifier(), nvars, body);
                break;
            }
            case TermKind::Annotated: {
                auto* at = t->as_annot();
                std::vector<Annotation> nann;
                nann.reserve(at->annotations().size());
                for (const auto& a : at->annotations()) {
                    Annotation na;
                    na.key = dst_.intern_string(a.key);
                    if (std::holds_alternative<std::string_view>(a.value)) {
                        na.value = dst_.intern_string(std::get<std::string_view>(a.value));
                    } else if (std::holds_alternative<Term*>(a.value)) {
                        na.value = translate_term(std::get<Term*>(a.value));
                    } else if (std::holds_alternative<std::vector<std::string_view>>(a.value)) {
                        std::vector<std::string_view> vs;
                        for (auto sv : std::get<std::vector<std::string_view>>(a.value)) vs.push_back(dst_.intern_string(sv));
                        na.value = std::move(vs);
                    } else if (std::holds_alternative<std::vector<Term*>>(a.value)) {
                        std::vector<Term*> vt;
                        for (Term* x : std::get<std::vector<Term*>>(a.value)) vt.push_back(translate_term(x));
                        na.value = std::move(vt);
                    } else if (std::holds_alternative<bool>(a.value)) {
                        na.value = std::get<bool>(a.value);
                    }
                    nann.push_back(std::move(na));
                }
                res = dst_.annotated_term(nann, translate_term(at->subterm()));
                break;
            }
            case TermKind::Lambda: {
                auto* lm = t->as_lambda();
                std::vector<TermVariable*> nvars, prev;
                for (TermVariable* v : lm->variables()) {
                    auto pit = var_map_.find(v);
                    prev.push_back(pit != var_map_.end() ? pit->second : nullptr);
                    TermVariable* nv = dst_.create_term_variable(v->name(), translate_sort(v->sort()));
                    var_map_[v] = nv;
                    nvars.push_back(nv);
                }
                Term* body = translate_term(lm->subterm());
                for (size_t i = 0; i < lm->variables().size(); ++i) {
                    if (prev[i]) var_map_[lm->variables()[i]] = prev[i];
                    else var_map_.erase(lm->variables()[i]);
                }
                res = dst_.lambda(nvars, body);
                break;
            }
            case TermKind::Match: {
                auto* mt = t->as_match();
                Term* data = translate_term(mt->data_term());
                std::vector<MatchTerm::Case> cases;
                cases.reserve(mt->cases().size());
                for (const auto& c : mt->cases()) {
                    MatchTerm::Case nc;
                    nc.constructor = c.constructor ? translate_fun(c.constructor) : nullptr;
                    std::vector<TermVariable*> prev;
                    prev.reserve(c.vars.size());
                    for (TermVariable* v : c.vars) {
                        auto pit = var_map_.find(v);
                        prev.push_back(pit != var_map_.end() ? pit->second : nullptr);
                        TermVariable* nv = dst_.create_term_variable(v->name(), translate_sort(v->sort()));
                        var_map_[v] = nv;
                        nc.vars.push_back(nv);
                    }
                    nc.body = translate_term(c.body);
                    for (size_t i = 0; i < c.vars.size(); ++i) {
                        if (prev[i]) var_map_[c.vars[i]] = prev[i];
                        else var_map_.erase(c.vars[i]);
                    }
                    cases.push_back(std::move(nc));
                }
                res = dst_.match(data, cases);
                break;
            }
        }
        if (var_map_.empty()) term_map_[t] = res;
        return res;
    }

    bool clone_declarations() {
        bool added = false;
        for (const auto& e : src_.declared_sorts()) {
            SortSymbol* ss = e.value;
            if (ss->is_internal()) continue;
            if (ss->is_datatype()) {
                if (ensure_datatype(ss)) added = true;
            } else if (!dst_.lookup_sort_symbol(ss->name())) {
                dst_.declare_sort(ss->name(), ss->num_params());
                added = true;
            }
        }
        for (FunctionSymbol* f : src_.all_declared_funs_order()) {
            if (f->is_constructor() || f->is_selector() || f->is_tester()) continue;
            if (f->is_uninterpreted() || f->is_defined()) {
                if (!dst_.lookup_declared_fun(f->name())) added = true;
                (void)translate_fun(f);
            }
        }
        return added;
    }

private:
    bool ensure_datatype(SortSymbol* ss) {
        if (!ss || !ss->is_datatype() || sort_sym_map_.count(ss)) return false;
        if (SortSymbol* existing = dst_.lookup_sort_symbol(ss->name())) {
            sort_sym_map_[ss] = existing;
            return false;
        }
        SortSymbol* dst_sym = dst_.declare_datatype_symbol(ss->name(), ss->num_params());
        sort_sym_map_[ss] = dst_sym;
        std::vector<Sort*> new_params;
        std::vector<std::pair<SortSymbol*, Sort*>> prev;
        for (uint32_t pi = 0; pi < ss->dt_params().size(); ++pi) {
            Sort* op = ss->dt_params()[pi];
            auto pit = sort_var_map_.find(op->symbol());
            prev.emplace_back(op->symbol(), pit != sort_var_map_.end() ? pit->second : nullptr);
            Sort* np = dst_.create_sort_variable(op->name(), pi);
            sort_var_map_[op->symbol()] = np;
            new_params.push_back(np);
        }
        std::vector<DataTypeConstructor> nctors;
        for (const auto& oc : ss->dt_constructors()) {
            DataTypeConstructor nc;
            nc.name = dst_.intern_string(oc.name);
            for (size_t si = 0; si < oc.selectors.size(); ++si) {
                nc.selectors.push_back(dst_.intern_string(oc.selectors[si]));
                nc.selector_sorts.push_back(translate_sort(oc.selector_sorts[si]));
            }
            nctors.push_back(std::move(nc));
        }
        for (const auto& [sym, old_s] : prev) {
            if (old_s) sort_var_map_[sym] = old_s;
            else sort_var_map_.erase(sym);
        }
        dst_.register_datatype_constructors(dst_sym, new_params, nctors);
        return true;
    }

    Theory& src_;
    Theory& dst_;
    std::unordered_map<Sort*, Sort*> sort_map_;
    std::unordered_map<SortSymbol*, SortSymbol*> sort_sym_map_;
    std::unordered_map<SortSymbol*, Sort*> sort_var_map_;
    std::unordered_map<FunctionSymbol*, FunctionSymbol*> fun_map_;
    std::unordered_map<Term*, Term*> term_map_;
    std::unordered_map<TermVariable*, TermVariable*> var_map_;
};

bool contains_quantifier(const Term* root) {
    if (!root) return false;
    std::unordered_set<const Term*> vis;
    std::vector<const Term*> stk{root};
    while (!stk.empty()) {
        const Term* t = stk.back();
        stk.pop_back();
        if (!t || !vis.insert(t).second) continue;
        if (t->is_quantified()) return true;
        if (t->is_annotated()) {
            stk.push_back(t->as_annot()->subterm());
        } else if (t->is_let()) {
            for (Term* v : t->as_let()->values()) stk.push_back(v);
            stk.push_back(t->as_let()->subterm());
        } else if (t->is_application()) {
            for (Term* p : t->as_app()->parameters()) stk.push_back(p);
        } else if (t->is_match()) {
            stk.push_back(t->as_match()->data_term());
            for (const auto& c : t->as_match()->cases()) stk.push_back(c.body);
        }
    }
    return false;
}

Term* apply_lra_qe_if_needed(Theory& th, Term* f, bool enabled) {
    if (!enabled || !contains_quantifier(f)) return f;
    bool changed = false;
    Term* res = mbp::eliminate_lra_quantifiers(th, f, changed);
    return (changed && res) ? res : f;
}

std::string reason_str(ReasonUnknown r) {
    switch (r) {
        case ReasonUnknown::NONE: return "";
        case ReasonUnknown::MEMOUT: return "memout";
        case ReasonUnknown::TIMEOUT: return "timeout";
        case ReasonUnknown::INCOMPLETE: return "incomplete";
        case ReasonUnknown::CANCELLED: return "cancelled";
        case ReasonUnknown::CRASHED: return "crashed";
        case ReasonUnknown::RESOURCE_OUT: return "resource out";
    }
    return "unknown";
}

Term* build_soft_cost_term(Theory& th, const std::vector<SoftConstraint>& softs) {
    bool all_int = true;
    for (const auto& sc : softs) {
        if (!sc.weight.is_integral()) { all_int = false; break; }
    }
    Sort* s = all_int ? th.int_sort() : th.real_sort();
    Term* zero = th.constant(Rational::zero(), s);
    if (softs.empty()) return zero;
    std::vector<Term*> parts;
    parts.reserve(softs.size());
    for (const auto& sc : softs) {
        if (sc.weight.is_zero()) continue;
        parts.push_back(th.mk_ite(sc.formula, zero, th.constant(sc.weight, s)));
    }
    if (parts.empty()) return zero;
    if (parts.size() == 1) return parts[0];
    Sort* s2[2] = {s, s};
    return th.term(th.get_function(smtlib::PLUS, s2), parts);
}

Term* mk_strict_better(Theory& th, const OptContext::Objective& obj, const OptValue& ref,
                       bool use_bv_cost = false) {
    if (!ref.is_finite()) return th.false_term();
    if (obj.kind == OptContext::ObjKind::MaxSmt) {
        if (use_bv_cost) {
            return build_bv_cost_bound(th, obj.softs, ref.finite, true);
        }
        Term* ct = build_soft_cost_term(th, obj.softs);
        Sort* s = ct->sort();
        Sort* s2[2] = {s, s};
        return th.term(th.get_function(smtlib::LT, s2), ct, th.constant(ref.finite, s));
    }
    Sort* s = obj.term->sort()->real_sort();
    if (s->is_bitvec_sort()) {
        uint32_t w = s->bitvec_width();
        Sort* s2[2] = {s, s};
        Term* rv = th.bitvec_const(ref.finite.numerator(), w);
        return th.term(th.get_function(obj.kind == OptContext::ObjKind::Maximize ? smtlib::BVUGT : smtlib::BVULT, s2),
                       obj.term, rv);
    }
    Sort* s2[2] = {s, s};
    if (obj.kind == OptContext::ObjKind::Maximize) {
        return th.term(th.get_function(ref.eps_coeff < 0 ? smtlib::GEQ : smtlib::GT, s2),
                       obj.term, th.constant(ref.finite, s));
    }
    return th.term(th.get_function(ref.eps_coeff > 0 ? smtlib::LEQ : smtlib::LT, s2),
                   obj.term, th.constant(ref.finite, s));
}

Term* mk_no_worse(Theory& th, const OptContext::Objective& obj, const OptValue& ref,
                  bool use_bv_cost = false) {
    if (!ref.is_finite()) return th.true_term();
    if (obj.kind == OptContext::ObjKind::MaxSmt) {
        if (use_bv_cost) {
            return build_bv_cost_bound(th, obj.softs, ref.finite, false);
        }
        Term* ct = build_soft_cost_term(th, obj.softs);
        Sort* s = ct->sort();
        Sort* s2[2] = {s, s};
        return th.term(th.get_function(smtlib::LEQ, s2), ct, th.constant(ref.finite, s));
    }
    Sort* s = obj.term->sort()->real_sort();
    if (s->is_bitvec_sort()) {
        uint32_t w = s->bitvec_width();
        Sort* s2[2] = {s, s};
        Term* rv = th.bitvec_const(ref.finite.numerator(), w);
        return th.term(th.get_function(obj.kind == OptContext::ObjKind::Maximize ? smtlib::BVUGE : smtlib::BVULE, s2),
                       obj.term, rv);
    }
    Sort* s2[2] = {s, s};
    if (obj.kind == OptContext::ObjKind::Maximize) {
        return th.term(th.get_function(smtlib::GEQ, s2), obj.term, th.constant(ref.finite, s));
    }
    return th.term(th.get_function(smtlib::LEQ, s2), obj.term, th.constant(ref.finite, s));
}

OptValue eval_objective_val(HelixSolver& w, const OptContext::Objective& obj) {
    if (obj.kind == OptContext::ObjKind::MaxSmt) {
        if (obj.softs.empty()) return OptValue::zero();
        std::vector<Term*> ts;
        ts.reserve(obj.softs.size());
        for (const auto& sc : obj.softs) ts.push_back(sc.formula);
        auto vals = w.get_value(ts);
        Term* tt = w.theory().true_term();
        Rational cost = Rational::zero();
        for (size_t i = 0; i < obj.softs.size(); ++i) {
            if (vals[i].value != tt) cost = cost.add(obj.softs[i].weight);
        }
        return OptValue::from_rational(cost);
    }
    Term* arr[1] = {obj.term};
    auto vals = w.get_value(arr);
    if (vals.empty() || !vals[0].value || !vals[0].value->is_constant()) return OptValue::zero();
    Term* v = vals[0].value;
    if (v->sort()->is_bitvec_sort()) {
        return OptValue::from_rational(Rational::value_of(v->as_const()->as_bigint()));
    }
    return OptValue::from_rational(v->as_const()->rational());
}

} // namespace

struct OptContext::WorkerState {
    struct ScopeMark {
        size_t hard_count = 0;
        size_t tracked_count = 0;
        size_t init_count = 0;
        size_t tracked_undo_pos = 0;
        bool decl_dirty = false;
    };

    std::unique_ptr<HelixSolver> solver;
    OptTranslator tr;
    OptTranslator tr_back;

    // Configuration fingerprint.
    bool pure_linear_mode = false;
    bool has_maxsmt = false;
    bool elim_quantifiers = true;
    std::string logic;
    int64_t timeout_ms = 0;
    int64_t rlimit = 0;
    int64_t random_seed = 0;

    // Incremental sync state (lockstep with OptContext's push/pop stack).
    size_t cloned_scope = 0;
    size_t synced_hard_count = 0;
    size_t synced_tracked_count = 0;
    size_t synced_init_count = 0;
    std::vector<ScopeMark> marks;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> tracked_set;
    std::vector<Term*> tracked_undo;

    // Persistent Pareto scope (kept open across successive check() calls for clause reuse).
    bool pareto_blocks_active = false;
    size_t pareto_blocked_count = 0;
    uint64_t pareto_epoch = 0;
    std::vector<Term*> pareto_assumps;

    WorkerState(Theory& src_th, std::unique_ptr<HelixSolver> s)
        : solver(std::move(s)),
          tr(src_th, solver->theory()),
          tr_back(solver->theory(), src_th) {}

    bool matches_config(bool lin, bool maxsmt, const OptParams& p, size_t cur_init_size) const {
        return pure_linear_mode == lin &&
               has_maxsmt == maxsmt &&
               elim_quantifiers == p.elim_quantifiers &&
               logic == p.logic &&
               timeout_ms == p.timeout_ms &&
               rlimit == p.rlimit &&
               random_seed == p.random_seed &&
               cur_init_size >= synced_init_count;
    }

    void sync_slice(OptContext& ctx,
                    size_t tracked_end,
                    size_t hard_end,
                    size_t init_end) {
        if (tr.clone_declarations() && !marks.empty()) {
            marks.back().decl_dirty = true;
        }
        while (synced_tracked_count < tracked_end) {
            const auto& [tf, tl] = ctx.tracked_[synced_tracked_count++];
            if (tracked_set.insert(tf).second) {
                tracked_undo.push_back(tf);
            }
            Term* wtf = apply_lra_qe_if_needed(solver->theory(), tr.translate_term(tf), elim_quantifiers);
            Term* wtl = tr.translate_term(tl);
            solver->assert_term(solver->theory().mk_implies(wtl, wtf));
        }
        while (synced_hard_count < hard_end) {
            Term* hf = ctx.hard_[synced_hard_count++];
            if (tracked_set.count(hf)) continue;
            Term* whf = apply_lra_qe_if_needed(solver->theory(), tr.translate_term(hf), elim_quantifiers);
            solver->assert_term(whf);
        }
        while (synced_init_count < init_end) {
            const auto& [v, val] = ctx.init_vals_[synced_init_count++];
            solver->set_initial_value(tr.translate_term(v), tr.translate_term(val));
        }
    }
};

OptContext::OptContext(Theory& th) : th_(th) {}

OptContext::~OptContext() = default;

void OptContext::unwind_worker_pareto() {
    if (!worker_ || !worker_->pareto_blocks_active) return;
    worker_->solver->pop(1);
    worker_->pareto_blocks_active = false;
    worker_->pareto_blocked_count = 0;
    worker_->pareto_assumps.clear();
}

void OptContext::reset_worker() {
    worker_.reset();
}

void OptContext::reset_pareto() {
    unwind_worker_pareto();
    pareto_active_ = false;
    pareto_points_.clear();
    ++pareto_epoch_;
}

void OptContext::push() {
    hard_marks_.push_back(hard_.size());
    tracked_marks_.push_back(tracked_.size());
    init_marks_.push_back(init_vals_.size());
    obj_marks_.push_back(objectives_.size());
    soft_trail_marks_.push_back(soft_term_trail_.size());
    reset_pareto();
    if (worker_) {
        if (worker_->marks.size() + 1 != hard_marks_.size()) {
            reset_worker();
        } else {
            // Flush any pending level-k assertions before pushing level k+1 so they stay in level k.
            worker_->sync_slice(*this, tracked_.size(), hard_.size(), init_vals_.size());
            worker_->marks.push_back({worker_->synced_hard_count,
                                      worker_->synced_tracked_count,
                                      worker_->synced_init_count,
                                      worker_->tracked_undo.size()});
            worker_->solver->push(1);
        }
    }
}

void OptContext::pop(uint32_t levels) {
    if (levels > hard_marks_.size()) {
        throw SMTLIBException("Cannot pop beyond optimize scope stack level 0");
    }
    unwind_worker_pareto();
    for (uint32_t i = 0; i < levels; ++i) {
        hard_.resize(hard_marks_.back());
        hard_marks_.pop_back();
        tracked_.resize(tracked_marks_.back());
        tracked_marks_.pop_back();
        init_vals_.resize(init_marks_.back());
        init_marks_.pop_back();
        size_t st_lim = soft_trail_marks_.back();
        soft_trail_marks_.pop_back();
        while (soft_term_trail_.size() > st_lim) {
            size_t oi = soft_term_trail_.back();
            soft_term_trail_.pop_back();
            objectives_[oi].softs.pop_back();
        }
        size_t obj_lim = obj_marks_.back();
        obj_marks_.pop_back();
        while (objectives_.size() > obj_lim) {
            if (objectives_.back().kind == ObjKind::MaxSmt) {
                soft_id_to_idx_.erase(objectives_.back().soft_id);
            }
            objectives_.pop_back();
        }
        if (worker_) {
            if (worker_->marks.empty() ||
                hard_marks_.size() < worker_->cloned_scope ||
                worker_->marks.back().decl_dirty ||
                init_vals_.size() < worker_->marks.back().init_count) {
                reset_worker();
            } else {
                auto mk = worker_->marks.back();
                worker_->marks.pop_back();
                worker_->solver->pop(1);
                worker_->synced_hard_count = mk.hard_count;
                worker_->synced_tracked_count = mk.tracked_count;
                worker_->synced_init_count = mk.init_count;
                while (worker_->tracked_undo.size() > mk.tracked_undo_pos) {
                    worker_->tracked_set.erase(worker_->tracked_undo.back());
                    worker_->tracked_undo.pop_back();
                }
            }
        }
    }
    model_.available = false;
    unsat_core_.clear();
    last_result_ = LBool::UNKNOWN;
    reset_pareto();
}

void OptContext::add_hard(Term* f) {
    if (!f || !f->sort()->is_bool_sort()) {
        throw SMTLIBException("Hard constraint must have sort Bool");
    }
    hard_.push_back(f);
    reset_pareto();
}

void OptContext::add_hard_tracked(Term* f, Term* track_lit) {
    if (!f || !f->sort()->is_bool_sort() || !track_lit || !track_lit->sort()->is_bool_sort()) {
        throw SMTLIBException("Tracked constraint and label must have sort Bool");
    }
    hard_.push_back(f);
    tracked_.emplace_back(f, track_lit);
    reset_pareto();
}

unsigned OptContext::add_soft(Term* f, const Rational& weight, std::string_view id) {
    if (!f || !f->sort()->is_bool_sort()) {
        throw SMTLIBException("Soft constraint must have sort Bool");
    }
    if (weight.is_negative()) {
        throw SMTLIBException("Soft constraint weight must be non-negative");
    }
    std::string key(id);
    auto it = soft_id_to_idx_.find(key);
    unsigned idx = 0;
    if (it == soft_id_to_idx_.end()) {
        idx = static_cast<unsigned>(objectives_.size());
        Objective obj;
        obj.kind = ObjKind::MaxSmt;
        obj.soft_id = key;
        obj.lower = OptValue::zero();
        obj.upper = OptValue::zero();
        objectives_.push_back(std::move(obj));
        soft_id_to_idx_.emplace(std::move(key), idx);
    } else {
        idx = it->second;
    }
    if (!weight.is_zero()) {
        objectives_[idx].softs.push_back({f, weight});
        soft_term_trail_.push_back(idx);
    }
    reset_pareto();
    return idx;
}

unsigned OptContext::add_objective(Term* obj, bool is_max) {
    if (!obj) throw SMTLIBException("Objective term must not be null");
    Sort* rs = obj->sort()->real_sort();
    if (!rs->is_int_sort() && !rs->is_real_sort() && !rs->is_bitvec_sort()) {
        throw SMTLIBException("Objective must be Int, Real, or BitVec");
    }
    unsigned idx = static_cast<unsigned>(objectives_.size());
    Objective o;
    o.kind = is_max ? ObjKind::Maximize : ObjKind::Minimize;
    o.term = obj;
    objectives_.push_back(std::move(o));
    reset_pareto();
    return idx;
}

void OptContext::set_initial_value(Term* var, Term* val) {
    if (!var || !val) throw SMTLIBException("Initial value var and value must not be null");
    init_vals_.emplace_back(var, val);
}

const OptContext::Objective& OptContext::objective(unsigned idx) const {
    if (idx >= objectives_.size()) throw SMTLIBException("Objective index out of bounds");
    return objectives_[idx];
}

Term* OptContext::get_objective_term(unsigned idx) const {
    const auto& o = objective(idx);
    if (o.kind == ObjKind::MaxSmt) {
        return build_soft_cost_term(th_, o.softs);
    }
    return o.term;
}

OptValue OptContext::get_lower_value(unsigned idx) const { return objective(idx).lower; }
OptValue OptContext::get_upper_value(unsigned idx) const { return objective(idx).upper; }

Term* OptContext::get_lower_term(unsigned idx) const {
    const auto& o = objective(idx);
    bool prefer_int = true;
    if (o.kind != ObjKind::MaxSmt && o.term && o.term->sort()->real_sort()->is_real_sort()) {
        prefer_int = false;
    }
    return o.lower.to_term(th_, prefer_int);
}

Term* OptContext::get_upper_term(unsigned idx) const {
    const auto& o = objective(idx);
    bool prefer_int = true;
    if (o.kind != ObjKind::MaxSmt && o.term && o.term->sort()->real_sort()->is_real_sort()) {
        prefer_int = false;
    }
    return o.upper.to_term(th_, prefer_int);
}

std::vector<Term*> OptContext::get_lower_vector(unsigned idx) const {
    return objective(idx).lower.to_vector_terms(th_);
}

std::vector<Term*> OptContext::get_upper_vector(unsigned idx) const {
    return objective(idx).upper.to_vector_terms(th_);
}

OptContext::WorkerState& OptContext::ensure_worker(bool pure_linear_mode, bool has_maxsmt) {
    if (worker_ && worker_->matches_config(pure_linear_mode, has_maxsmt, params_, init_vals_.size()) &&
        worker_->marks.size() == hard_marks_.size() &&
        worker_->synced_hard_count <= hard_.size() &&
        worker_->synced_tracked_count <= tracked_.size()) {
        ++stats_.worker_reuses;
        worker_->sync_slice(*this, tracked_.size(), hard_.size(), init_vals_.size());
        return *worker_;
    }

    auto s = std::make_unique<HelixSolver>();
    s->set_option(":print-success", false);
    s->set_option(":produce-models", true);
    s->set_option(":produce-assertions", true);
    s->set_option(":produce-unsat-assumptions", true);
    // User assertions were already validated against the declared logic; the internal
    // worker synthesizes auxiliary proxy equations (e.g. (= @opt_i (- v1 v2))) and
    // MaxSMT cost sums that must not be rejected under strict QF_IDL/QF_RDL checks.
    s->set_option(":strict-logic-check", false);
    if (params_.timeout_ms > 0) s->set_option(":timeout", params_.timeout_ms);
    if (params_.rlimit > 0) s->set_option(":reproducible-resource-limit", params_.rlimit);
    if (params_.random_seed != 0) s->set_option(":random-seed", params_.random_seed);
    if (pure_linear_mode) {
        s->set_option(":diff-logic-fast", false);
        s->set_option(":core-preproc", false);
    }
    if (!params_.logic.empty() && !has_maxsmt) {
        s->set_logic(params_.logic);
    } else {
        s->theory().set_logic(Logics::all_logic());
    }

    worker_ = std::make_unique<WorkerState>(th_, std::move(s));
    worker_->pure_linear_mode = pure_linear_mode;
    worker_->has_maxsmt = has_maxsmt;
    worker_->elim_quantifiers = params_.elim_quantifiers;
    worker_->logic = params_.logic;
    worker_->timeout_ms = params_.timeout_ms;
    worker_->rlimit = params_.rlimit;
    worker_->random_seed = params_.random_seed;
    ++stats_.worker_builds;

    // Mirror existing push/pop scopes so future pop() stays in lockstep.
    const size_t n_scopes = hard_marks_.size();
    worker_->cloned_scope = n_scopes;
    for (size_t lvl = 0; lvl <= n_scopes; ++lvl) {
        size_t h_end = (lvl < n_scopes) ? hard_marks_[lvl] : hard_.size();
        size_t t_end = (lvl < n_scopes) ? tracked_marks_[lvl] : tracked_.size();
        size_t i_end = (lvl < n_scopes) ? init_marks_[lvl] : init_vals_.size();
        worker_->sync_slice(*this, t_end, h_end, i_end);
        if (lvl < n_scopes) {
            worker_->marks.push_back({worker_->synced_hard_count,
                                      worker_->synced_tracked_count,
                                      worker_->synced_init_count,
                                      worker_->tracked_undo.size()});
            worker_->solver->push(1);
        }
    }
    return *worker_;
}

void OptContext::copy_model_from(HelixSolver& worker,
                                 const std::vector<std::pair<FunctionSymbol*, Term*>>& wconsts,
                                 const std::string& wmodel_str,
                                 const std::vector<ModelBuilder::FuncInterpData>& wfis,
                                 const std::vector<std::pair<Sort*, std::vector<Term*>>>& wunivs,
                                 const std::vector<ModelBuilder::DivZeroEntry>& wdz,
                                 const std::vector<ModelBuilder::FpPartialEntry>& wfp) {
    OptTranslator tr(worker.theory(), th_);
    model_.available = true;
    model_.model_string = wmodel_str;
    model_.const_interps.clear();
    model_.const_interps.reserve(wconsts.size());
    for (const auto& [fn, val] : wconsts) {
        model_.const_interps.emplace_back(tr.translate_fun(fn), tr.translate_term(val));
    }
    model_.func_interps.clear();
    model_.func_interps.reserve(wfis.size());
    for (const auto& rf : wfis) {
        ModelBuilder::FuncInterpData nf;
        nf.fun = tr.translate_fun(rf.fun);
        nf.else_val = tr.translate_term(rf.else_val);
        nf.entries.reserve(rf.entries.size());
        for (const auto& e : rf.entries) {
            ModelBuilder::FunEntry ne;
            ne.args.reserve(e.args.size());
            for (Term* a : e.args) ne.args.push_back(tr.translate_term(a));
            ne.ret = tr.translate_term(e.ret);
            nf.entries.push_back(std::move(ne));
        }
        model_.func_interps.push_back(std::move(nf));
    }
    model_.sort_universes.clear();
    model_.sort_universes.reserve(wunivs.size());
    for (const auto& [s, u] : wunivs) {
        Sort* ts = tr.translate_sort(s);
        std::vector<Term*> tu;
        tu.reserve(u.size());
        for (Term* t : u) tu.push_back(tr.translate_term(t));
        model_.sort_universes.emplace_back(ts, std::move(tu));
    }
    model_.div_zero_interps.clear();
    model_.div_zero_interps.reserve(wdz.size());
    for (const auto& e : wdz) {
        Term* tv = e.value ? tr.translate_term(e.value) : nullptr;
        if (tv) model_.div_zero_interps.push_back({e.op, e.dividend, tv});
    }
    model_.fp_partial_interps = wfp;
}

void OptContext::capture_worker_unsat_core(WorkerState& ws,
                                           const std::vector<Term*>& assumptions,
                                           bool had_assumps) {
    unsat_core_.clear();
    if (!had_assumps && tracked_.empty()) return;
    std::vector<Term*> raw = ws.solver->get_unsat_assumptions();
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen;
    for (Term* a : raw) {
        Term* ta = ws.tr_back.translate_term(a);
        if (seen.insert(ta).second) unsat_core_.push_back(ta);
    }
    (void)assumptions;
}

LBool OptContext::optimize(const std::vector<Term*>& assumptions) {
    auto t0 = std::chrono::steady_clock::now();
    ++stats_.check_calls;
    unsat_core_.clear();
    reason_unknown_.clear();

    bool has_maxsmt = false;
    bool any_lin = false;
    bool any_quant_hard = false;
    if (params_.elim_quantifiers) {
        for (Term* hf : hard_) {
            if (contains_quantifier(hf)) { any_quant_hard = true; break; }
        }
    }
    std::vector<Term*> all_hard = hard_;
    all_hard.insert(all_hard.end(), assumptions.begin(), assumptions.end());
    for (const auto& obj : objectives_) {
        if (obj.kind == ObjKind::MaxSmt) {
            has_maxsmt = true;
        } else if (params_.priority != "pareto" &&
                   (is_pure_linear_problem(all_hard, obj.term) || any_quant_hard)) {
            any_lin = true;
        }
    }

    WorkerState& ws = ensure_worker(any_lin, has_maxsmt);
    const bool reusing_pareto = (params_.priority == "pareto" &&
                                 pareto_active_ &&
                                 ws.pareto_blocks_active &&
                                 ws.pareto_epoch == pareto_epoch_ &&
                                 ws.pareto_assumps == assumptions);
    if (!reusing_pareto) {
        unwind_worker_pareto();
    }

    // First verify base satisfiability (and extract exact unsat core if UNSAT!) on the SAME worker.
    const bool need_assumps = !assumptions.empty() || !tracked_.empty();
    if (!reusing_pareto) {
        model_.available = false;
        std::vector<Term*> all_a;
        all_a.reserve(tracked_.size() + assumptions.size());
        for (const auto& [_, tl] : tracked_) all_a.push_back(ws.tr.translate_term(tl));
        for (Term* a : assumptions) all_a.push_back(ws.tr.translate_term(a));
        ++stats_.solver_checks;
        LBool r0 = all_a.empty() ? ws.solver->check_sat() : ws.solver->check_sat_assuming(all_a);
        if (r0 == LBool::UNSAT) {
            capture_worker_unsat_core(ws, assumptions, need_assumps);
            last_result_ = LBool::UNSAT;
            stats_.last_time_sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
            return LBool::UNSAT;
        }
        if (r0 == LBool::UNKNOWN) {
            reason_unknown_ = reason_str(ws.solver->reason_unknown());
            last_result_ = LBool::UNKNOWN;
            stats_.last_time_sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
            return LBool::UNKNOWN;
        }
        if (objectives_.empty()) {
            std::vector<std::pair<FunctionSymbol*, Term*>> wc;
            std::string wm;
            std::vector<ModelBuilder::FuncInterpData> wfis;
            std::vector<std::pair<Sort*, std::vector<Term*>>> wunivs;
            std::vector<ModelBuilder::DivZeroEntry> wdz;
            std::vector<ModelBuilder::FpPartialEntry> wfp;
            capture_solver_model(*ws.solver, wc, wm, wfis, wunivs, wdz, wfp);
            copy_model_from(*ws.solver, wc, wm, wfis, wunivs, wdz, wfp);
            last_result_ = LBool::SAT;
            stats_.last_time_sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
            return LBool::SAT;
        }
    }

    LBool res = LBool::UNKNOWN;
    if (params_.priority == "box") {
        res = execute_box(ws, assumptions);
    } else if (params_.priority == "pareto") {
        res = execute_pareto(ws, assumptions);
    } else {
        res = execute_lex(ws, assumptions);
    }
    last_result_ = res;
    stats_.last_time_sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    return res;
}

LBool OptContext::execute_lex(WorkerState& ws, const std::vector<Term*>& assumptions) {
    struct ScopedWorkerPop {
        HelixSolver& s;
        explicit ScopedWorkerPop(HelixSolver& solver) : s(solver) { s.push(1); }
        ~ScopedWorkerPop() { s.pop(1); }
    };

    HelixSolver& w = *ws.solver;
    ScopedWorkerPop sc(w);
    for (const auto& [_, tl] : tracked_) w.assert_term(ws.tr.translate_term(tl));
    for (Term* a : assumptions) w.assert_term(ws.tr.translate_term(a));

    OptSmtConfig cfg;
    cfg.bisect_rounds = params_.bisect_rounds;
    cfg.engine = params_.optsmt_engine;

    bool have_any_model = false;
    LBool overall = LBool::SAT;

    for (size_t i = 0; i < objectives_.size(); ++i) {
        auto& obj = objectives_[i];
        const bool is_last = (i + 1 == objectives_.size());
        ++stats_.solver_checks;

        if (obj.kind == ObjKind::MaxSmt) {
            std::vector<SoftConstraint> wsofts;
            wsofts.reserve(obj.softs.size());
            for (const auto& sc_item : obj.softs) {
                wsofts.push_back({ws.tr.translate_term(sc_item.formula), sc_item.weight});
            }
            MaxSmtConfig ms_cfg{params_.maxlex_enable, params_.enable_core_rotate,
                                params_.maxres_lp_relaxation, params_.elim_01};
            auto mr = solve_maxsmt(w, wsofts, params_.maxsat_engine, !is_last, nullptr, ms_cfg);
            obj.lower = mr.lower;
            obj.upper = mr.upper;
            if (mr.status == LBool::UNSAT) {
                return LBool::UNSAT;
            }
            if (mr.status == LBool::SAT) {
                copy_model_from(w, mr.const_model, mr.model_string,
                                mr.func_interps, mr.sort_universes, mr.div_zero_interps,
                                mr.fp_partial_interps);
                have_any_model = true;
            } else {
                overall = LBool::UNKNOWN;
                reason_unknown_ = mr.reason_unknown;
                if (!mr.const_model.empty()) {
                    copy_model_from(w, mr.const_model, mr.model_string,
                                    mr.func_interps, mr.sort_universes, mr.div_zero_interps,
                                    mr.fp_partial_interps);
                    have_any_model = true;
                }
                break;
            }
            continue;
        }

        Term* wobj = ws.tr.translate_term(obj.term);
        bool pure_lin = is_pure_linear_problem(w.get_assertions(), wobj);
        auto or_res = optimize_objective(w, wobj, obj.kind == ObjKind::Maximize, cfg, !is_last, pure_lin);
        obj.lower = or_res.lower;
        obj.upper = or_res.upper;

        if (or_res.status == LBool::UNSAT) {
            return LBool::UNSAT;
        }
        if (or_res.have_model) {
            if (or_res.status == LBool::SAT || !have_any_model) {
                copy_model_from(w, or_res.const_model, or_res.model_string,
                                or_res.func_interps, or_res.sort_universes, or_res.div_zero_interps,
                                or_res.fp_partial_interps);
                have_any_model = true;
            }
        }
        if (or_res.status == LBool::UNKNOWN) {
            overall = LBool::UNKNOWN;
            reason_unknown_ = or_res.reason_unknown;
            break;
        }
    }
    return overall;
}

LBool OptContext::execute_box(WorkerState& ws, const std::vector<Term*>& assumptions) {
    struct ScopedWorkerPop {
        HelixSolver& s;
        explicit ScopedWorkerPop(HelixSolver& solver) : s(solver) { s.push(1); }
        ~ScopedWorkerPop() { s.pop(1); }
    };

    HelixSolver& w = *ws.solver;
    ScopedWorkerPop base_sc(w);
    for (const auto& [_, tl] : tracked_) w.assert_term(ws.tr.translate_term(tl));
    for (Term* a : assumptions) w.assert_term(ws.tr.translate_term(a));

    OptSmtConfig cfg;
    cfg.bisect_rounds = params_.bisect_rounds;
    cfg.engine = params_.optsmt_engine;

    bool have_model = false;
    LBool overall = LBool::SAT;

    // Symba-style cooperative solving for non-MaxSMT box objectives on the shared worker.
    if (params_.optsmt_engine == "symba") {
        std::vector<BoxObjectiveSpec> specs;
        std::vector<size_t> spec_to_obj;
        auto base_asserts = w.get_assertions();
        for (size_t i = 0; i < objectives_.size(); ++i) {
            const auto& obj = objectives_[i];
            if (obj.kind == ObjKind::MaxSmt) continue;
            Term* wobj = ws.tr.translate_term(obj.term);
            bool pure_lin = is_pure_linear_problem(base_asserts, wobj);
            specs.push_back({wobj, obj.kind == ObjKind::Maximize, pure_lin});
            spec_to_obj.push_back(i);
        }
        if (specs.size() >= 2) {
            ++stats_.solver_checks;
            auto sr = optimize_box_symba(w, specs, cfg);
            for (size_t k = 0; k < spec_to_obj.size(); ++k) {
                auto& obj = objectives_[spec_to_obj[k]];
                obj.lower = sr.results[k].lower;
                obj.upper = sr.results[k].upper;
            }
            if (sr.have_model) {
                copy_model_from(w, sr.const_model, sr.model_string,
                                sr.func_interps, sr.sort_universes, sr.div_zero_interps,
                                sr.fp_partial_interps);
                have_model = true;
            }
            if (sr.overall == LBool::UNSAT) return LBool::UNSAT;
            if (sr.overall == LBool::UNKNOWN) {
                overall = LBool::UNKNOWN;
                reason_unknown_ = sr.reason_unknown;
            }
            // Solve any remaining MaxSmt objectives on the same shared worker.
            for (size_t i = 0; i < objectives_.size(); ++i) {
                auto& obj = objectives_[i];
                if (obj.kind != ObjKind::MaxSmt) continue;
                ScopedWorkerPop obj_sc(w);
                ++stats_.solver_checks;
                std::vector<SoftConstraint> wsofts;
                wsofts.reserve(obj.softs.size());
                for (const auto& sc_item : obj.softs) {
                    wsofts.push_back({ws.tr.translate_term(sc_item.formula), sc_item.weight});
                }
                MaxSmtConfig ms_cfg{params_.maxlex_enable, params_.enable_core_rotate,
                                    params_.maxres_lp_relaxation, params_.elim_01};
                auto mr = solve_maxsmt(w, wsofts, params_.maxsat_engine, false, nullptr, ms_cfg);
                obj.lower = mr.lower;
                obj.upper = mr.upper;
                if (mr.status == LBool::UNSAT) return LBool::UNSAT;
                if (mr.status == LBool::SAT && !have_model) {
                    copy_model_from(w, mr.const_model, mr.model_string,
                                    mr.func_interps, mr.sort_universes, mr.div_zero_interps,
                                    mr.fp_partial_interps);
                    have_model = true;
                } else if (mr.status == LBool::UNKNOWN) {
                    overall = LBool::UNKNOWN;
                    reason_unknown_ = mr.reason_unknown;
                }
            }
            return overall;
        }
    }

    for (size_t i = 0; i < objectives_.size(); ++i) {
        auto& obj = objectives_[i];
        ScopedWorkerPop obj_sc(w);
        ++stats_.solver_checks;

        if (obj.kind == ObjKind::MaxSmt) {
            std::vector<SoftConstraint> wsofts;
            wsofts.reserve(obj.softs.size());
            for (const auto& sc_item : obj.softs) {
                wsofts.push_back({ws.tr.translate_term(sc_item.formula), sc_item.weight});
            }
            MaxSmtConfig ms_cfg{params_.maxlex_enable, params_.enable_core_rotate,
                                params_.maxres_lp_relaxation, params_.elim_01};
            auto mr = solve_maxsmt(w, wsofts, params_.maxsat_engine, false, nullptr, ms_cfg);
            obj.lower = mr.lower;
            obj.upper = mr.upper;
            if (mr.status == LBool::UNSAT) return LBool::UNSAT;
            if (mr.status == LBool::SAT && !have_model) {
                copy_model_from(w, mr.const_model, mr.model_string,
                                mr.func_interps, mr.sort_universes, mr.div_zero_interps,
                                mr.fp_partial_interps);
                have_model = true;
            } else if (mr.status == LBool::UNKNOWN) {
                overall = LBool::UNKNOWN;
                reason_unknown_ = mr.reason_unknown;
            }
            continue;
        }

        Term* wobj = ws.tr.translate_term(obj.term);
        bool pure_lin = is_pure_linear_problem(w.get_assertions(), wobj);
        auto or_res = optimize_objective(w, wobj, obj.kind == ObjKind::Maximize, cfg, false, pure_lin);
        obj.lower = or_res.lower;
        obj.upper = or_res.upper;
        if (or_res.status == LBool::UNSAT) return LBool::UNSAT;
        if (or_res.have_model && (!have_model || i + 1 == objectives_.size())) {
            copy_model_from(w, or_res.const_model, or_res.model_string,
                            or_res.func_interps, or_res.sort_universes, or_res.div_zero_interps,
                            or_res.fp_partial_interps);
            have_model = true;
        }
        if (or_res.status == LBool::UNKNOWN) {
            overall = LBool::UNKNOWN;
            reason_unknown_ = or_res.reason_unknown;
        }
    }
    return overall;
}

LBool OptContext::execute_pareto(WorkerState& ws, const std::vector<Term*>& assumptions) {
    HelixSolver& w = *ws.solver;
    bool use_bv_cost = false;
    for (Term* hf : hard_) {
        if (term_contains_fp(hf)) { use_bv_cost = true; break; }
    }
    if (!use_bv_cost) {
        for (Term* a : assumptions) {
            if (term_contains_fp(a)) { use_bv_cost = true; break; }
        }
    }
    if (!use_bv_cost) {
        for (const auto& obj : objectives_) {
            if (obj.kind == ObjKind::MaxSmt) {
                for (const auto& sc : obj.softs) {
                    if (term_contains_fp(sc.formula)) { use_bv_cost = true; break; }
                }
            } else if (term_contains_fp(obj.term)) {
                use_bv_cost = true;
            }
            if (use_bv_cost) break;
        }
    }
    if (!ws.pareto_blocks_active ||
        ws.pareto_epoch != pareto_epoch_ ||
        ws.pareto_assumps != assumptions) {
        unwind_worker_pareto();
        w.push(1);
        ws.pareto_blocks_active = true;
        ws.pareto_blocked_count = 0;
        ws.pareto_epoch = pareto_epoch_;
        ws.pareto_assumps = assumptions;
        for (const auto& [_, tl] : tracked_) w.assert_term(ws.tr.translate_term(tl));
        for (Term* a : assumptions) w.assert_term(ws.tr.translate_term(a));
    }

    std::vector<Objective> w_objs;
    w_objs.reserve(objectives_.size());
    for (const auto& obj : objectives_) {
        Objective wobj = obj;
        if (obj.kind == ObjKind::MaxSmt) {
            wobj.softs.clear();
            wobj.softs.reserve(obj.softs.size());
            for (const auto& sc_item : obj.softs) {
                wobj.softs.push_back({ws.tr.translate_term(sc_item.formula), sc_item.weight});
            }
        } else {
            wobj.term = ws.tr.translate_term(obj.term);
        }
        w_objs.push_back(std::move(wobj));
    }

    // Incrementally assert only newly discovered Pareto-optimal blocking clauses.
    while (ws.pareto_blocked_count < pareto_points_.size()) {
        const auto& pt = pareto_points_[ws.pareto_blocked_count++];
        std::vector<Term*> disj;
        disj.reserve(w_objs.size());
        for (size_t i = 0; i < w_objs.size(); ++i) {
            disj.push_back(mk_strict_better(w.theory(), w_objs[i], pt[i], use_bv_cost));
        }
        if (disj.empty()) {
            w.assert_term(w.theory().false_term());
        } else if (disj.size() == 1) {
            w.assert_term(disj[0]);
        } else {
            w.assert_term(w.theory().mk_or(disj));
        }
    }

    ++stats_.solver_checks;
    LBool r = w.check_sat();
    if (r == LBool::UNSAT) {
        model_.available = false;
        return LBool::UNSAT;
    }
    if (r == LBool::UNKNOWN) {
        reason_unknown_ = reason_str(w.reason_unknown());
        return LBool::UNKNOWN;
    }

    // Guided Improvement Algorithm (GIA): climb from feasible point until non-dominated.
    std::vector<OptValue> cur;
    cur.reserve(w_objs.size());
    auto eval_all = [&]() {
        cur.clear();
        for (const auto& wobj : w_objs) {
            cur.push_back(eval_objective_val(w, wobj));
        }
    };

    eval_all();
    std::vector<std::pair<FunctionSymbol*, Term*>> best_c;
    std::string best_ms;
    std::vector<ModelBuilder::FuncInterpData> best_fis;
    std::vector<std::pair<Sort*, std::vector<Term*>>> best_univs;
    std::vector<ModelBuilder::DivZeroEntry> best_dz;
    std::vector<ModelBuilder::FpPartialEntry> best_fp;
    capture_solver_model(w, best_c, best_ms, best_fis, best_univs, best_dz, best_fp);

    bool has_real_obj = false;
    for (const auto& obj : objectives_) {
        if (obj.kind != ObjKind::MaxSmt && obj.term && obj.term->sort()->real_sort()->is_real_sort()) {
            has_real_obj = true;
            break;
        }
    }

    OptSmtConfig opt_cfg;
    opt_cfg.bisect_rounds = params_.bisect_rounds;
    opt_cfg.engine = params_.optsmt_engine;
    MaxSmtConfig ms_cfg{params_.maxlex_enable, params_.enable_core_rotate,
                        params_.maxres_lp_relaxation, params_.elim_01};

    // Cone step for continuous Real Pareto fronts (inspired by Z3's pareto_cone_rlimit):
    // inside the dominating cone >= cur, sequentially maximize each objective to jump
    // straight onto a true non-dominated Pareto-extreme point.
    auto run_cone_step = [&]() {
        if (!has_real_obj || !params_.pareto_cone_step || w_objs.empty()) return;
        w.push(1);
        for (size_t i = 0; i < w_objs.size(); ++i) {
            w.assert_term(mk_no_worse(w.theory(), w_objs[i], cur[i], use_bv_cost));
        }
        for (size_t i = 0; i < w_objs.size(); ++i) {
            const auto& wobj = w_objs[i];
            ++stats_.solver_checks;
            if (wobj.kind == ObjKind::MaxSmt) {
                auto mr = solve_maxsmt(w, wobj.softs, params_.maxsat_engine, true, nullptr, ms_cfg);
                if (mr.status == LBool::SAT && mr.upper.is_finite()) {
                    cur[i] = mr.upper;
                    best_c = std::move(mr.const_model);
                    best_ms = std::move(mr.model_string);
                    best_fis = std::move(mr.func_interps);
                    best_univs = std::move(mr.sort_universes);
                    best_dz = std::move(mr.div_zero_interps);
                    best_fp = std::move(mr.fp_partial_interps);
                } else {
                    break;
                }
                continue;
            }
            bool pure_lin = is_pure_linear_problem(w.get_assertions(), wobj.term);
            bool is_max = (wobj.kind == ObjKind::Maximize);
            auto or_res = optimize_objective(w, wobj.term, is_max, opt_cfg, true, pure_lin);
            if (or_res.status != LBool::SAT) break;
            const OptValue& opt_v = is_max ? or_res.upper : or_res.lower;
            if (opt_v.is_finite() && !opt_v.has_eps()) {
                cur[i] = opt_v;
                if (or_res.have_model) {
                    best_c = std::move(or_res.const_model);
                    best_ms = std::move(or_res.model_string);
                    best_fis = std::move(or_res.func_interps);
                    best_univs = std::move(or_res.sort_universes);
                    best_dz = std::move(or_res.div_zero_interps);
                    best_fp = std::move(or_res.fp_partial_interps);
                }
            } else {
                break;
            }
        }
        w.pop(1);
    };

    run_cone_step();

    constexpr uint32_t kMaxClimb = 10000;
    bool proven_optimal = false;
    for (uint32_t step = 0; step < kMaxClimb; ++step) {
        std::vector<Term*> no_worse;
        std::vector<Term*> strict;
        no_worse.reserve(w_objs.size());
        strict.reserve(w_objs.size());
        for (size_t i = 0; i < w_objs.size(); ++i) {
            no_worse.push_back(mk_no_worse(w.theory(), w_objs[i], cur[i], use_bv_cost));
            strict.push_back(mk_strict_better(w.theory(), w_objs[i], cur[i], use_bv_cost));
        }
        w.push(1);
        for (Term* nw : no_worse) w.assert_term(nw);
        if (strict.size() == 1) w.assert_term(strict[0]);
        else if (strict.size() > 1) w.assert_term(w.theory().mk_or(strict));
        ++stats_.solver_checks;
        LBool cr = w.check_sat();
        if (cr == LBool::SAT) {
            eval_all();
            capture_solver_model(w, best_c, best_ms, best_fis, best_univs, best_dz, best_fp);
            w.pop(1);
            run_cone_step();
            continue;
        }
        w.pop(1);
        if (cr == LBool::UNSAT) {
            proven_optimal = true;
            break;
        }
        reason_unknown_ = reason_str(w.reason_unknown());
        return LBool::UNKNOWN;
    }

    if (!proven_optimal) {
        reason_unknown_ = "pareto improvement limit reached";
        return LBool::UNKNOWN;
    }

    pareto_active_ = true;
    pareto_points_.push_back(cur);
    for (size_t i = 0; i < objectives_.size(); ++i) {
        objectives_[i].lower = cur[i];
        objectives_[i].upper = cur[i];
    }
    copy_model_from(w, best_c, best_ms, best_fis, best_univs, best_dz, best_fp);
    return LBool::SAT;
}

void OptContext::display_assignment(std::ostream& out) const {
    out << "(objectives\n";
    for (const auto& o : objectives_) {
        std::string label;
        OptValue val;
        if (o.kind == ObjKind::MaxSmt) {
            label = o.soft_id.empty() ? "soft" : o.soft_id;
            val = o.upper;
        } else {
            label = print_term::format_term(o.term, false);
            val = (o.kind == ObjKind::Maximize) ? o.upper : o.lower;
        }
        out << " (" << label << " " << val.format_smt2() << ")\n";
    }
    out << ")\n";
}

std::string OptContext::to_string() const {
    std::ostringstream os;
    if (!params_.logic.empty()) {
        os << "(set-logic " << params_.logic << ")\n";
    }
    for (const auto& e : th_.declared_sorts()) {
        if (!e.value->is_internal() && !e.value->is_datatype()) {
            os << "(declare-sort " << e.key << " " << e.value->num_params() << ")\n";
        }
    }
    for (FunctionSymbol* f : th_.all_declared_funs_order()) {
        if (!f->is_uninterpreted() || f->is_defined() || f->is_intern() ||
            f->is_constructor() || f->is_selector() || f->is_tester()) continue;
        os << "(declare-fun " << f->name() << " (";
        for (size_t i = 0; i < f->num_params(); ++i) {
            if (i > 0) os << " ";
            os << f->param_sorts()[i]->to_string();
        }
        os << ") " << f->return_sort()->to_string() << ")\n";
    }
    for (Term* hf : hard_) {
        os << "(assert " << print_term::format_term(hf, false) << ")\n";
    }
    for (const auto& o : objectives_) {
        if (o.kind == ObjKind::MaxSmt) {
            for (const auto& sc : o.softs) {
                os << "(assert-soft " << print_term::format_term(sc.formula, false)
                   << " :weight " << sc.weight.to_string();
                if (!o.soft_id.empty()) os << " :id " << o.soft_id;
                os << ")\n";
            }
        } else {
            os << "(" << (o.kind == ObjKind::Maximize ? "maximize" : "minimize")
               << " " << print_term::format_term(o.term, false) << ")\n";
        }
    }
    os << "(check-sat)\n";
    return os.str();
}

Term* OptContext::evaluate_in_model(Term* root) const {
    if (!root || !model_.available) return root;
    std::unordered_map<FunctionSymbol*, Term*> cmap;
    cmap.reserve(model_.const_interps.size() * 2 + 1);
    for (const auto& [fn, val] : model_.const_interps) cmap[fn] = val;
    std::unordered_map<FunctionSymbol*, const ModelBuilder::FuncInterpData*> fmap;
    fmap.reserve(model_.func_interps.size() * 2 + 1);
    for (const auto& fi : model_.func_interps) fmap[fi.fun] = &fi;

    std::unordered_map<TermVariable*, Term*> env;
    std::function<Term*(Term*)> eval = [&](Term* t) -> Term* {
        if (!t) return t;
        while (t->is_annotated()) t = t->as_annot()->subterm();
        if (t->is_constant()) return t;
        if (t->is_variable()) {
            auto it = env.find(t->as_var());
            return it != env.end() ? it->second : t;
        }
        if (t->is_let()) {
            auto* lt = t->as_let();
            std::vector<Term*> vals;
            vals.reserve(lt->values().size());
            for (Term* v : lt->values()) vals.push_back(eval(v));
            std::vector<Term*> prev;
            prev.reserve(lt->variables().size());
            for (size_t i = 0; i < lt->variables().size(); ++i) {
                auto pit = env.find(lt->variables()[i]);
                prev.push_back(pit != env.end() ? pit->second : nullptr);
                env[lt->variables()[i]] = vals[i];
            }
            Term* r = eval(lt->subterm());
            for (size_t i = 0; i < lt->variables().size(); ++i) {
                if (prev[i]) env[lt->variables()[i]] = prev[i];
                else env.erase(lt->variables()[i]);
            }
            return r;
        }
        if (!t->is_application()) return t;
        auto* app = t->as_app();
        FunctionSymbol* fn = app->function();
        if (fn->is_defined() && fn->definition()) {
            auto dvars = fn->definition_vars();
            std::vector<Term*> arg_vals;
            arg_vals.reserve(app->num_params());
            for (Term* p : app->parameters()) arg_vals.push_back(eval(p));
            std::vector<Term*> prev;
            prev.reserve(dvars.size());
            for (size_t i = 0; i < dvars.size() && i < arg_vals.size(); ++i) {
                auto pit = env.find(dvars[i]);
                prev.push_back(pit != env.end() ? pit->second : nullptr);
                env[dvars[i]] = arg_vals[i];
            }
            Term* r = eval(fn->definition());
            for (size_t i = 0; i < prev.size(); ++i) {
                if (prev[i]) env[dvars[i]] = prev[i];
                else env.erase(dvars[i]);
            }
            return r;
        }
        if (app->num_params() == 0) {
            if (fn == th_.true_term()->as_app()->function()) return th_.true_term();
            if (fn == th_.false_term()->as_app()->function()) return th_.false_term();
            fp::RoundingMode rm_val;
            if (Theory::is_rm_const(app, &rm_val)) return th_.rm_const(rm_val);
            auto it = cmap.find(fn);
            if (it != cmap.end()) return it->second;
            return t;
        }
        std::string_view nm = fn->name();
        if (nm == smtlib::NOT && app->num_params() == 1) {
            Term* a = eval(app->param(0));
            if (a == th_.true_term()) return th_.false_term();
            if (a == th_.false_term()) return th_.true_term();
            return t;
        }
        if (nm == smtlib::AND) {
            bool any_unknown = false;
            for (Term* p : app->parameters()) {
                Term* v = eval(p);
                if (v == th_.false_term()) return th_.false_term();
                if (v != th_.true_term()) any_unknown = true;
            }
            return any_unknown ? t : th_.true_term();
        }
        if (nm == smtlib::OR) {
            bool any_unknown = false;
            for (Term* p : app->parameters()) {
                Term* v = eval(p);
                if (v == th_.true_term()) return th_.true_term();
                if (v != th_.false_term()) any_unknown = true;
            }
            return any_unknown ? t : th_.false_term();
        }
        if (nm == smtlib::IMPLIES) {
            bool any_unknown = false;
            for (size_t i = 0; i + 1 < app->num_params(); ++i) {
                Term* v = eval(app->param(i));
                if (v == th_.false_term()) return th_.true_term();
                if (v != th_.true_term()) any_unknown = true;
            }
            Term* cons = eval(app->param(app->num_params() - 1));
            if (cons == th_.true_term()) return th_.true_term();
            if (any_unknown) return t;
            return cons;
        }
        if (nm == smtlib::XOR && app->num_params() >= 2) {
            bool acc = false;
            for (Term* p : app->parameters()) {
                Term* v = eval(p);
                if (v == th_.true_term()) acc = !acc;
                else if (v != th_.false_term()) return t;
            }
            return acc ? th_.true_term() : th_.false_term();
        }
        if (nm == smtlib::ITE && app->num_params() == 3) {
            Term* c = eval(app->param(0));
            if (c == th_.true_term()) return eval(app->param(1));
            if (c == th_.false_term()) return eval(app->param(2));
            return t;
        }
        if (nm == smtlib::CONST_SYM && app->sort()->is_array_sort() && app->num_params() == 1) {
            return th_.term(fn, eval(app->param(0)));
        }
        if (nm == smtlib::STORE && app->num_params() == 3) {
            return th_.term(fn, eval(app->param(0)), eval(app->param(1)), eval(app->param(2)));
        }
        if (nm == smtlib::SELECT && app->num_params() == 2) {
            Term* arr = eval(app->param(0));
            Term* idx = eval(app->param(1));
            auto vals_eq = [](Term* a, Term* b) {
                if (a == b) return true;
                if (a && b && a->is_constant() && b->is_constant()) {
                    if (a->sort()->is_numeric_sort() && b->sort()->is_numeric_sort()) {
                        return a->as_const()->rational() == b->as_const()->rational();
                    }
                    if (a->as_const()->const_kind() == b->as_const()->const_kind()) {
                        if (a->as_const()->is_string()) {
                            return a->as_const()->raw_string() == b->as_const()->raw_string();
                        }
                        if (a->as_const()->is_fp() || a->as_const()->is_bitvec() || a->as_const()->is_finite_field()) {
                            return a->sort()->real_sort()->equals_sort(b->sort()->real_sort()) &&
                                   a->as_const()->as_bigint() == b->as_const()->as_bigint();
                        }
                    }
                }
                fp::RoundingMode rma, rmb;
                if (Theory::is_rm_const(a, &rma) && Theory::is_rm_const(b, &rmb)) {
                    return rma == rmb;
                }
                return false;
            };
            while (arr && arr->is_application()) {
                auto* aa = arr->as_app();
                if (aa->function()->name() == smtlib::STORE && aa->num_params() == 3) {
                    if (vals_eq(aa->param(1), idx)) return aa->param(2);
                    arr = aa->param(0);
                    continue;
                }
                if (aa->function()->name() == smtlib::CONST_SYM && aa->num_params() == 1) {
                    return aa->param(0);
                }
                break;
            }
            return th_.term(fn, arr, idx);
        }
        if (Term* bvr = ModelBuilder::eval_bv_app(th_, app, eval)) return bvr;
        if (Term* fpr = ModelBuilder::eval_fp_app(th_, app, eval, true, &model_.fp_partial_interps)) return fpr;

        if (fn->is_constructor()) {
            std::vector<Term*> cav;
            cav.reserve(app->num_params());
            for (Term* p : app->parameters()) cav.push_back(eval(p));
            return th_.term(fn, cav);
        }
        if (fn->is_selector() && app->num_params() == 1) {
            Term* dv = eval(app->param(0));
            if (dv && dv->is_application() && dv->as_app()->function()->is_constructor()) {
                SortSymbol* dsym = dv->sort()->real_sort()->symbol();
                for (const auto& dc : dsym->dt_constructors()) {
                    if (dc.name != dv->as_app()->function()->name()) continue;
                    for (size_t k = 0; k < dc.selectors.size(); ++k) {
                        if (dc.selectors[k] == nm) return dv->as_app()->param(k);
                    }
                }
            }
            auto fit = fmap.find(fn);
            if (fit != fmap.end()) {
                for (const auto& e : fit->second->entries) {
                    if (e.args.size() == 1 && e.args[0] == dv) return e.ret;
                }
                if (fit->second->else_val) return fit->second->else_val;
            }
            return th_.term(fn, dv);
        }
        if (fn->is_tester() && !fn->indices().empty() && app->num_params() == 1) {
            Term* dv = eval(app->param(0));
            if (dv && dv->is_application() && dv->as_app()->function()->is_constructor()) {
                return dv->as_app()->function()->name() == fn->indices()[0]
                    ? th_.true_term() : th_.false_term();
            }
            return th_.false_term();
        }

        std::vector<Term*> args;
        args.reserve(app->num_params());
        bool all_const = true;
        for (Term* p : app->parameters()) {
            Term* v = eval(p);
            args.push_back(v);
            if (!v || !v->is_constant()) all_const = false;
        }
        auto vals_eq_opt = [&](Term* a, Term* b) -> std::optional<bool> {
            if (!a || !b) return std::nullopt;
            if (a == b) return true;
            bool ab = (a == th_.true_term() || a == th_.false_term());
            bool bb = (b == th_.true_term() || b == th_.false_term());
            if (ab && bb) return a == b;
            fp::RoundingMode rma, rmb;
            if (Theory::is_rm_const(a, &rma) && Theory::is_rm_const(b, &rmb)) {
                return rma == rmb;
            }
            if (a->is_constant() && b->is_constant()) {
                if (a->sort()->is_numeric_sort() && b->sort()->is_numeric_sort()) {
                    return a->as_const()->rational() == b->as_const()->rational();
                }
                if (a->as_const()->const_kind() == b->as_const()->const_kind()) {
                    if (a->as_const()->is_string()) {
                        return a->as_const()->raw_string() == b->as_const()->raw_string();
                    }
                    if (a->as_const()->is_fp() || a->as_const()->is_bitvec() || a->as_const()->is_finite_field()) {
                        return a->sort()->real_sort()->equals_sort(b->sort()->real_sort()) &&
                               a->as_const()->as_bigint() == b->as_const()->as_bigint();
                    }
                    if (a->sort()->real_sort()->equals_sort(b->sort()->real_sort())) {
                        return a->as_const()->rational() == b->as_const()->rational();
                    }
                }
            }
            if (a->is_application() && b->is_application() &&
                a->as_app()->num_params() == 0 && b->as_app()->num_params() == 0 &&
                a->as_app()->function()->is_model_value() &&
                b->as_app()->function()->is_model_value() &&
                a->sort()->real_sort()->equals_sort(b->sort()->real_sort())) {
                return a == b;
            }
            return std::nullopt;
        };
        if (nm == smtlib::EQUALS && args.size() >= 2) {
            bool any_unknown = false;
            for (size_t i = 1; i < args.size(); ++i) {
                auto eq = vals_eq_opt(args[0], args[i]);
                if (eq.has_value() && !*eq) return th_.false_term();
                if (!eq.has_value()) any_unknown = true;
            }
            if (!any_unknown) return th_.true_term();
        }
        if (nm == smtlib::DISTINCT && args.size() >= 2) {
            bool any_unknown = false;
            for (size_t i = 0; i < args.size(); ++i) {
                for (size_t j = i + 1; j < args.size(); ++j) {
                    auto eq = vals_eq_opt(args[i], args[j]);
                    if (eq.has_value() && *eq) return th_.false_term();
                    if (!eq.has_value()) any_unknown = true;
                }
            }
            if (!any_unknown) return th_.true_term();
        }
        if (!args.empty() && all_const && args[0]->sort()->is_numeric_sort()) {
            Sort* rs = app->sort()->real_sort();
            auto get_r = [](Term* v) { return v->as_const()->rational(); };
            auto mk_b = [&](bool b) { return b ? th_.true_term() : th_.false_term(); };
            if (nm == smtlib::PLUS) {
                Rational acc = Rational::zero();
                for (Term* a : args) acc = acc.add(get_r(a));
                return th_.constant(acc, rs);
            }
            if (nm == smtlib::MINUS) {
                if (args.size() == 1) return th_.constant(get_r(args[0]).negate(), rs);
                Rational acc = get_r(args[0]);
                for (size_t i = 1; i < args.size(); ++i) acc = acc.sub(get_r(args[i]));
                return th_.constant(acc, rs);
            }
            if (nm == smtlib::MUL) {
                Rational acc = Rational::one();
                for (Term* a : args) acc = acc.mul(get_r(a));
                return th_.constant(acc, rs);
            }
            if (nm == smtlib::DIVIDE && args.size() >= 2) {
                bool zero_div = false;
                Rational acc = get_r(args[0]);
                for (size_t i = 1; i < args.size(); ++i) {
                    Rational d = get_r(args[i]);
                    if (d.is_zero()) { zero_div = true; break; }
                    acc = acc.div(d);
                }
                if (!zero_div) return th_.constant(acc, rs);
            }
            if (nm == smtlib::DIV && args.size() == 2 && !get_r(args[1]).is_zero() &&
                get_r(args[0]).is_integral() && get_r(args[1]).is_integral()) {
                Rational d = get_r(args[1]);
                Rational q = get_r(args[0]).div(d);
                return th_.constant(d.signum() > 0 ? q.floor() : q.ceil(), th_.int_sort());
            }
            if (nm == smtlib::MOD && args.size() == 2 && !get_r(args[1]).is_zero() &&
                get_r(args[0]).is_integral() && get_r(args[1]).is_integral()) {
                Rational a = get_r(args[0]);
                Rational d = get_r(args[1]);
                Rational q = a.div(d);
                Rational qi = d.signum() > 0 ? q.floor() : q.ceil();
                return th_.constant(a.sub(d.mul(qi)), th_.int_sort());
            }
            if (nm == smtlib::ABS && args.size() == 1) {
                return th_.constant(get_r(args[0]).abs(), rs);
            }
            if (nm == smtlib::TO_REAL && args.size() == 1) {
                return th_.constant(get_r(args[0]), th_.real_sort());
            }
            if (nm == smtlib::TO_INT && args.size() == 1) {
                return th_.constant(get_r(args[0]).floor(), th_.int_sort());
            }
            if (nm == smtlib::IS_INT && args.size() == 1) {
                return mk_b(get_r(args[0]).is_integral());
            }
            if (nm == smtlib::DIVISIBLE && args.size() == 1 && !fn->indices().empty() &&
                get_r(args[0]).is_integral()) {
                BigInt d(std::string(fn->indices()[0]));
                if (!d.is_zero()) {
                    Rational r = get_r(args[0]).div(Rational::value_of(d));
                    return mk_b(r.is_integral());
                }
            }
            if (nm == smtlib::LT && args.size() >= 2) {
                bool ok = true;
                for (size_t i = 0; i + 1 < args.size(); ++i) {
                    if (!(get_r(args[i]) < get_r(args[i + 1]))) { ok = false; break; }
                }
                return mk_b(ok);
            }
            if (nm == smtlib::LEQ && args.size() >= 2) {
                bool ok = true;
                for (size_t i = 0; i + 1 < args.size(); ++i) {
                    if (!(get_r(args[i]) <= get_r(args[i + 1]))) { ok = false; break; }
                }
                return mk_b(ok);
            }
            if (nm == smtlib::GT && args.size() >= 2) {
                bool ok = true;
                for (size_t i = 0; i + 1 < args.size(); ++i) {
                    if (!(get_r(args[i]) > get_r(args[i + 1]))) { ok = false; break; }
                }
                return mk_b(ok);
            }
            if (nm == smtlib::GEQ && args.size() >= 2) {
                bool ok = true;
                for (size_t i = 0; i + 1 < args.size(); ++i) {
                    if (!(get_r(args[i]) >= get_r(args[i + 1]))) { ok = false; break; }
                }
                return mk_b(ok);
            }
        }
        auto fit = fmap.find(fn);
        if (fit != fmap.end()) {
            for (const auto& e : fit->second->entries) {
                if (e.args.size() != args.size()) continue;
                bool match = true;
                for (size_t i = 0; i < args.size(); ++i) {
                    auto eq = vals_eq_opt(e.args[i], args[i]);
                    if (!eq.has_value() || !*eq) { match = false; break; }
                }
                if (match) return e.ret;
            }
            if (fit->second->else_val) return fit->second->else_val;
        }
        return t;
    };
    return eval(root);
}

void OptContext::apply_results_from(const OptContext& src) {
    stats_ = src.stats_;
    last_result_ = src.last_result_;
    reason_unknown_ = src.reason_unknown_;
    unsat_core_ = src.unsat_core_;
    model_ = src.model_;
    const size_t n = std::min(objectives_.size(), src.objectives_.size());
    for (size_t i = 0; i < n; ++i) {
        objectives_[i].lower = src.objectives_[i].lower;
        objectives_[i].upper = src.objectives_[i].upper;
    }
}

void OptContext::clone_state_from(const OptContext& src,
                                  const std::function<Term*(Term*)>& tr_term,
                                  const std::function<FunctionSymbol*(FunctionSymbol*)>& tr_fun,
                                  const std::function<Sort*(Sort*)>& tr_sort) {
    reset_worker();
    params_ = src.params_;
    stats_ = src.stats_;
    last_result_ = src.last_result_;
    reason_unknown_ = src.reason_unknown_;
    hard_.clear();
    for (Term* t : src.hard_) hard_.push_back(tr_term(t));
    tracked_.clear();
    for (const auto& [a, l] : src.tracked_) tracked_.emplace_back(tr_term(a), tr_term(l));
    init_vals_.clear();
    for (const auto& [v, val] : src.init_vals_) init_vals_.emplace_back(tr_term(v), tr_term(val));
    objectives_.clear();
    soft_id_to_idx_.clear();
    for (size_t i = 0; i < src.objectives_.size(); ++i) {
        const auto& so = src.objectives_[i];
        Objective d;
        d.kind = so.kind;
        d.term = so.term ? tr_term(so.term) : nullptr;
        d.soft_id = so.soft_id;
        for (const auto& sc : so.softs) d.softs.push_back({tr_term(sc.formula), sc.weight});
        d.lower = so.lower;
        d.upper = so.upper;
        objectives_.push_back(std::move(d));
        if (so.kind == ObjKind::MaxSmt) {
            soft_id_to_idx_[so.soft_id] = static_cast<unsigned>(i);
        }
    }
    soft_term_trail_ = src.soft_term_trail_;
    hard_marks_ = src.hard_marks_;
    tracked_marks_ = src.tracked_marks_;
    init_marks_ = src.init_marks_;
    obj_marks_ = src.obj_marks_;
    soft_trail_marks_ = src.soft_trail_marks_;
    unsat_core_.clear();
    for (Term* c : src.unsat_core_) unsat_core_.push_back(tr_term(c));
    pareto_active_ = src.pareto_active_;
    pareto_points_ = src.pareto_points_;
    pareto_epoch_ = src.pareto_epoch_;

    model_.available = src.model_.available;
    model_.model_string = src.model_.model_string;
    model_.const_interps.clear();
    for (const auto& [f, v] : src.model_.const_interps) {
        model_.const_interps.emplace_back(tr_fun(f), tr_term(v));
    }
    model_.func_interps.clear();
    for (const auto& fi : src.model_.func_interps) {
        ModelBuilder::FuncInterpData nfi;
        nfi.fun = tr_fun(fi.fun);
        nfi.else_val = tr_term(fi.else_val);
        for (const auto& e : fi.entries) {
            ModelBuilder::FunEntry ne;
            for (Term* a : e.args) ne.args.push_back(tr_term(a));
            ne.ret = tr_term(e.ret);
            nfi.entries.push_back(std::move(ne));
        }
        model_.func_interps.push_back(std::move(nfi));
    }
    model_.sort_universes.clear();
    for (const auto& [s, u] : src.model_.sort_universes) {
        std::vector<Term*> nu;
        for (Term* t : u) nu.push_back(tr_term(t));
        model_.sort_universes.emplace_back(tr_sort(s), std::move(nu));
    }
    model_.div_zero_interps.clear();
    for (const auto& e : src.model_.div_zero_interps) {
        model_.div_zero_interps.push_back({e.op, e.dividend, e.value ? tr_term(e.value) : nullptr});
    }
    model_.fp_partial_interps = src.model_.fp_partial_interps;
}

} // namespace helix::opt
