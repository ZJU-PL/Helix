#include "opt/opt_context.hpp"
#include "logic/exceptions.hpp"
#include "logic/print_term.hpp"
#include "logic/smtlib_constants.hpp"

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
                    std::vector<TermVariable*> dvars;
                    dvars.reserve(f->definition_vars().size());
                    for (TermVariable* v : f->definition_vars()) {
                        TermVariable* nv = dst_.create_term_variable(v->name(), translate_sort(v->sort()));
                        var_map_[v] = nv;
                        dvars.push_back(nv);
                    }
                    Term* body = translate_term(f->definition());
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
        if (auto it = term_map_.find(t); it != term_map_.end()) return it->second;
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
        term_map_[t] = res;
        return res;
    }

    void clone_declarations() {
        for (const auto& e : src_.declared_sorts()) {
            SortSymbol* ss = e.value;
            if (ss->is_internal()) continue;
            if (ss->is_datatype()) ensure_datatype(ss);
            else if (!dst_.lookup_sort_symbol(ss->name())) dst_.declare_sort(ss->name(), ss->num_params());
        }
        for (FunctionSymbol* f : src_.all_declared_funs_order()) {
            if (f->is_constructor() || f->is_selector() || f->is_tester()) continue;
            if (f->is_uninterpreted() || f->is_defined()) (void)translate_fun(f);
        }
    }

private:
    void ensure_datatype(SortSymbol* ss) {
        if (!ss || !ss->is_datatype() || sort_sym_map_.count(ss)) return;
        if (SortSymbol* existing = dst_.lookup_sort_symbol(ss->name())) {
            sort_sym_map_[ss] = existing;
            return;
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

Term* mk_strict_better(Theory& th, const OptContext::Objective& obj, const OptValue& ref) {
    if (!ref.is_finite()) return th.false_term();
    if (obj.kind == OptContext::ObjKind::MaxSmt) {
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

Term* mk_no_worse(Theory& th, const OptContext::Objective& obj, const OptValue& ref) {
    if (!ref.is_finite()) return th.true_term();
    if (obj.kind == OptContext::ObjKind::MaxSmt) {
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

OptContext::OptContext(Theory& th) : th_(th) {}

void OptContext::reset_pareto() {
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
}

void OptContext::pop(uint32_t levels) {
    if (levels > hard_marks_.size()) {
        throw SMTLIBException("Cannot pop beyond optimize scope stack level 0");
    }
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

std::unique_ptr<HelixSolver> OptContext::make_worker(bool pure_linear_mode,
                                                     const std::vector<Term*>& extra_assumps) {
    auto w = std::make_unique<HelixSolver>();
    w->set_option(":print-success", false);
    w->set_option(":produce-models", true);
    w->set_option(":produce-assertions", true);
    w->set_option(":produce-unsat-assumptions", true);
    if (params_.timeout_ms > 0) w->set_option(":timeout", params_.timeout_ms);
    if (params_.rlimit > 0) w->set_option(":reproducible-resource-limit", params_.rlimit);
    if (params_.random_seed != 0) w->set_option(":random-seed", params_.random_seed);
    if (pure_linear_mode) {
        w->set_option(":diff-logic-fast", false);
        w->set_option(":core-preproc", false);
    }
    bool has_maxsmt = false;
    for (const auto& o : objectives_) {
        if (o.kind == ObjKind::MaxSmt) { has_maxsmt = true; break; }
    }
    if (!params_.logic.empty() && !has_maxsmt) {
        w->set_logic(params_.logic);
    } else {
        w->theory().set_logic(Logics::all_logic());
    }
    OptTranslator tr(th_, w->theory());
    tr.clone_declarations();

    // Build set of tracked formulas so we assert tracked implications for unsat core extraction.
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> tracked_set;
    for (const auto& [tf, tl] : tracked_) {
        tracked_set.insert(tf);
        Term* wtf = tr.translate_term(tf);
        Term* wtl = tr.translate_term(tl);
        w->assert_term(w->theory().mk_implies(wtl, wtf));
    }
    for (Term* hf : hard_) {
        if (tracked_set.count(hf)) continue;
        w->assert_term(tr.translate_term(hf));
    }
    for (const auto& [v, val] : init_vals_) {
        w->set_initial_value(tr.translate_term(v), tr.translate_term(val));
    }
    (void)extra_assumps;
    return w;
}

void OptContext::copy_model_from(HelixSolver& worker,
                                 const std::vector<std::pair<FunctionSymbol*, Term*>>& wconsts,
                                 const std::string& wmodel_str,
                                 const std::vector<ModelBuilder::FuncInterpData>& wfis,
                                 const std::vector<std::pair<Sort*, std::vector<Term*>>>& wunivs,
                                 const std::vector<ModelBuilder::DivZeroEntry>& wdz) {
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
}

void OptContext::capture_worker_unsat_core(HelixSolver& worker,
                                           const std::vector<Term*>& assumptions,
                                           bool had_assumps) {
    unsat_core_.clear();
    if (!had_assumps && tracked_.empty()) return;
    OptTranslator tr_back(worker.theory(), th_);
    std::vector<Term*> raw = worker.get_unsat_assumptions();
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen;
    for (Term* a : raw) {
        Term* ta = tr_back.translate_term(a);
        if (seen.insert(ta).second) unsat_core_.push_back(ta);
    }
    (void)assumptions;
}

LBool OptContext::optimize(const std::vector<Term*>& assumptions) {
    auto t0 = std::chrono::steady_clock::now();
    ++stats_.check_calls;
    unsat_core_.clear();
    reason_unknown_.clear();

    // First verify base satisfiability (and extract exact unsat core if UNSAT!).
    const bool need_assumps = !assumptions.empty() || !tracked_.empty();
    if (!pareto_active_ || params_.priority != "pareto") {
        model_.available = false;
        auto w0 = make_worker(false, assumptions);
        OptTranslator tr(th_, w0->theory());
        std::vector<Term*> all_a;
        all_a.reserve(tracked_.size() + assumptions.size());
        for (const auto& [_, tl] : tracked_) all_a.push_back(tr.translate_term(tl));
        for (Term* a : assumptions) all_a.push_back(tr.translate_term(a));
        ++stats_.solver_checks;
        LBool r0 = all_a.empty() ? w0->check_sat() : w0->check_sat_assuming(all_a);
        if (r0 == LBool::UNSAT) {
            capture_worker_unsat_core(*w0, assumptions, need_assumps);
            last_result_ = LBool::UNSAT;
            stats_.last_time_sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
            return LBool::UNSAT;
        }
        if (r0 == LBool::UNKNOWN) {
            reason_unknown_ = reason_str(w0->reason_unknown());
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
            capture_solver_model(*w0, wc, wm, wfis, wunivs, wdz);
            copy_model_from(*w0, wc, wm, wfis, wunivs, wdz);
            last_result_ = LBool::SAT;
            stats_.last_time_sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
            return LBool::SAT;
        }
    }

    LBool res = LBool::UNKNOWN;
    if (params_.priority == "box") {
        res = execute_box(assumptions);
    } else if (params_.priority == "pareto") {
        res = execute_pareto(assumptions);
    } else {
        res = execute_lex(assumptions);
    }
    last_result_ = res;
    stats_.last_time_sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    return res;
}

LBool OptContext::execute_lex(const std::vector<Term*>& assumptions) {
    // Work on a fresh solver carrying all hard constraints, tracked labels asserted, and assumptions.
    bool any_lin = false;
    std::vector<Term*> all_hard = hard_;
    all_hard.insert(all_hard.end(), assumptions.begin(), assumptions.end());
    for (const auto& obj : objectives_) {
        if (obj.kind != ObjKind::MaxSmt && is_pure_linear_problem(all_hard, obj.term)) {
            any_lin = true;
        }
    }

    auto w = make_worker(any_lin, assumptions);
    OptTranslator tr(th_, w->theory());
    for (const auto& [_, tl] : tracked_) w->assert_term(tr.translate_term(tl));
    for (Term* a : assumptions) w->assert_term(tr.translate_term(a));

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
            for (const auto& sc : obj.softs) {
                wsofts.push_back({tr.translate_term(sc.formula), sc.weight});
            }
            auto mr = solve_maxsmt(*w, wsofts, params_.maxsat_engine, !is_last);
            obj.lower = mr.lower;
            obj.upper = mr.upper;
            if (mr.status == LBool::UNSAT) {
                return LBool::UNSAT;
            }
            if (mr.status == LBool::SAT) {
                copy_model_from(*w, mr.const_model, mr.model_string,
                                mr.func_interps, mr.sort_universes, mr.div_zero_interps);
                have_any_model = true;
            } else {
                overall = LBool::UNKNOWN;
                reason_unknown_ = mr.reason_unknown;
                if (!mr.const_model.empty()) {
                    copy_model_from(*w, mr.const_model, mr.model_string,
                                    mr.func_interps, mr.sort_universes, mr.div_zero_interps);
                    have_any_model = true;
                }
                break;
            }
            continue;
        }

        Term* wobj = tr.translate_term(obj.term);
        bool pure_lin = is_pure_linear_problem(w->get_assertions(), wobj);
        auto or_res = optimize_objective(*w, wobj, obj.kind == ObjKind::Maximize, cfg, !is_last, pure_lin);
        obj.lower = or_res.lower;
        obj.upper = or_res.upper;

        if (or_res.status == LBool::UNSAT) {
            return LBool::UNSAT;
        }
        if (or_res.have_model) {
            // Preserve valid witness model (especially if a prior objective was open-bounded
            // and this one is unbounded, or this one hit bisection limit).
            if (or_res.status == LBool::SAT || !have_any_model) {
                copy_model_from(*w, or_res.const_model, or_res.model_string,
                                or_res.func_interps, or_res.sort_universes, or_res.div_zero_interps);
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

LBool OptContext::execute_box(const std::vector<Term*>& assumptions) {
    OptSmtConfig cfg;
    cfg.bisect_rounds = params_.bisect_rounds;
    cfg.engine = params_.optsmt_engine;

    bool have_model = false;
    LBool overall = LBool::SAT;
    std::vector<Term*> all_hard = hard_;
    all_hard.insert(all_hard.end(), assumptions.begin(), assumptions.end());

    for (size_t i = 0; i < objectives_.size(); ++i) {
        auto& obj = objectives_[i];
        bool pure_lin = (obj.kind != ObjKind::MaxSmt) && is_pure_linear_problem(all_hard, obj.term);
        auto w = make_worker(pure_lin, assumptions);
        OptTranslator tr(th_, w->theory());
        for (const auto& [_, tl] : tracked_) w->assert_term(tr.translate_term(tl));
        for (Term* a : assumptions) w->assert_term(tr.translate_term(a));
        ++stats_.solver_checks;

        if (obj.kind == ObjKind::MaxSmt) {
            std::vector<SoftConstraint> wsofts;
            wsofts.reserve(obj.softs.size());
            for (const auto& sc : obj.softs) {
                wsofts.push_back({tr.translate_term(sc.formula), sc.weight});
            }
            auto mr = solve_maxsmt(*w, wsofts, params_.maxsat_engine, false);
            obj.lower = mr.lower;
            obj.upper = mr.upper;
            if (mr.status == LBool::UNSAT) return LBool::UNSAT;
            if (mr.status == LBool::SAT && !have_model) {
                copy_model_from(*w, mr.const_model, mr.model_string,
                                mr.func_interps, mr.sort_universes, mr.div_zero_interps);
                have_model = true;
            } else if (mr.status == LBool::UNKNOWN) {
                overall = LBool::UNKNOWN;
                reason_unknown_ = mr.reason_unknown;
            }
            continue;
        }

        Term* wobj = tr.translate_term(obj.term);
        auto or_res = optimize_objective(*w, wobj, obj.kind == ObjKind::Maximize, cfg, false, pure_lin);
        obj.lower = or_res.lower;
        obj.upper = or_res.upper;
        if (or_res.status == LBool::UNSAT) return LBool::UNSAT;
        if (or_res.have_model && (!have_model || i + 1 == objectives_.size())) {
            copy_model_from(*w, or_res.const_model, or_res.model_string,
                            or_res.func_interps, or_res.sort_universes, or_res.div_zero_interps);
            have_model = true;
        }
        if (or_res.status == LBool::UNKNOWN) {
            overall = LBool::UNKNOWN;
            reason_unknown_ = or_res.reason_unknown;
        }
    }
    return overall;
}

LBool OptContext::execute_pareto(const std::vector<Term*>& assumptions) {
    auto w = make_worker(false, assumptions);
    OptTranslator tr(th_, w->theory());
    for (const auto& [_, tl] : tracked_) w->assert_term(tr.translate_term(tl));
    for (Term* a : assumptions) w->assert_term(tr.translate_term(a));

    // Block every previously enumerated Pareto-optimal point.
    for (const auto& pt : pareto_points_) {
        std::vector<Term*> disj;
        disj.reserve(objectives_.size());
        for (size_t i = 0; i < objectives_.size(); ++i) {
            disj.push_back(tr.translate_term(mk_strict_better(th_, objectives_[i], pt[i])));
        }
        if (disj.empty()) {
            w->assert_term(w->theory().false_term());
        } else if (disj.size() == 1) {
            w->assert_term(disj[0]);
        } else {
            w->assert_term(w->theory().mk_or(disj));
        }
    }

    ++stats_.solver_checks;
    LBool r = w->check_sat();
    if (r == LBool::UNSAT) {
        model_.available = false;
        return LBool::UNSAT;
    }
    if (r == LBool::UNKNOWN) {
        reason_unknown_ = reason_str(w->reason_unknown());
        return LBool::UNKNOWN;
    }

    // Guided Improvement Algorithm (GIA): climb from feasible point until non-dominated.
    std::vector<OptValue> cur;
    cur.reserve(objectives_.size());
    auto eval_all = [&]() {
        cur.clear();
        for (const auto& obj : objectives_) {
            // Translate objective to worker arena via memoized `tr`.
            Objective wobj = obj;
            if (obj.kind == ObjKind::MaxSmt) {
                wobj.softs.clear();
                for (const auto& sc : obj.softs) {
                    wobj.softs.push_back({tr.translate_term(sc.formula), sc.weight});
                }
            } else {
                wobj.term = tr.translate_term(obj.term);
            }
            cur.push_back(eval_objective_val(*w, wobj));
        }
    };

    eval_all();
    std::vector<std::pair<FunctionSymbol*, Term*>> best_c;
    std::string best_ms;
    std::vector<ModelBuilder::FuncInterpData> best_fis;
    std::vector<std::pair<Sort*, std::vector<Term*>>> best_univs;
    std::vector<ModelBuilder::DivZeroEntry> best_dz;
    capture_solver_model(*w, best_c, best_ms, best_fis, best_univs, best_dz);

    constexpr uint32_t kMaxClimb = 10000;
    bool proven_optimal = false;
    for (uint32_t step = 0; step < kMaxClimb; ++step) {
        std::vector<Term*> no_worse;
        std::vector<Term*> strict;
        no_worse.reserve(objectives_.size());
        strict.reserve(objectives_.size());
        for (size_t i = 0; i < objectives_.size(); ++i) {
            no_worse.push_back(tr.translate_term(mk_no_worse(th_, objectives_[i], cur[i])));
            strict.push_back(tr.translate_term(mk_strict_better(th_, objectives_[i], cur[i])));
        }
        w->push(1);
        for (Term* nw : no_worse) w->assert_term(nw);
        if (strict.size() == 1) w->assert_term(strict[0]);
        else if (strict.size() > 1) w->assert_term(w->theory().mk_or(strict));
        ++stats_.solver_checks;
        LBool cr = w->check_sat();
        if (cr == LBool::SAT) {
            eval_all();
            capture_solver_model(*w, best_c, best_ms, best_fis, best_univs, best_dz);
            w->pop(1);
            continue;
        }
        w->pop(1);
        if (cr == LBool::UNSAT) {
            proven_optimal = true;
            break;
        }
        reason_unknown_ = reason_str(w->reason_unknown());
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
    copy_model_from(*w, best_c, best_ms, best_fis, best_univs, best_dz);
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
        if (app->num_params() == 0) {
            if (fn == th_.true_term()->as_app()->function()) return th_.true_term();
            if (fn == th_.false_term()->as_app()->function()) return th_.false_term();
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
            for (Term* p : app->parameters()) {
                Term* v = eval(p);
                if (v == th_.false_term()) return th_.false_term();
                if (v != th_.true_term()) return t;
            }
            return th_.true_term();
        }
        if (nm == smtlib::OR) {
            for (Term* p : app->parameters()) {
                Term* v = eval(p);
                if (v == th_.true_term()) return th_.true_term();
                if (v != th_.false_term()) return t;
            }
            return th_.false_term();
        }
        if (nm == smtlib::IMPLIES) {
            for (size_t i = 0; i + 1 < app->num_params(); ++i) {
                Term* v = eval(app->param(i));
                if (v == th_.false_term()) return th_.true_term();
                if (v != th_.true_term()) return t;
            }
            return eval(app->param(app->num_params() - 1));
        }
        if (nm == smtlib::XOR && app->num_params() == 2) {
            Term* a = eval(app->param(0));
            Term* b = eval(app->param(1));
            if ((a == th_.true_term() || a == th_.false_term()) &&
                (b == th_.true_term() || b == th_.false_term())) {
                return (a != b) ? th_.true_term() : th_.false_term();
            }
            return t;
        }
        if (nm == smtlib::ITE && app->num_params() == 3) {
            Term* c = eval(app->param(0));
            if (c == th_.true_term()) return eval(app->param(1));
            if (c == th_.false_term()) return eval(app->param(2));
            return t;
        }
        if (Term* bvr = ModelBuilder::eval_bv_app(th_, app, eval)) return bvr;

        std::vector<Term*> args;
        args.reserve(app->num_params());
        bool all_const = true;
        for (Term* p : app->parameters()) {
            Term* v = eval(p);
            args.push_back(v);
            if (!v || !v->is_constant()) all_const = false;
        }
        if (nm == smtlib::EQUALS && args.size() >= 2 && all_const) {
            for (size_t i = 1; i < args.size(); ++i) {
                bool eq = (args[0] == args[i]);
                if (!eq && args[0]->sort()->is_numeric_sort() && args[i]->sort()->is_numeric_sort()) {
                    eq = (args[0]->as_const()->rational() == args[i]->as_const()->rational());
                }
                if (!eq) return th_.false_term();
            }
            return th_.true_term();
        }
        if (nm == smtlib::DISTINCT && args.size() >= 2 && all_const) {
            for (size_t i = 0; i < args.size(); ++i) {
                for (size_t j = i + 1; j < args.size(); ++j) {
                    bool eq = (args[i] == args[j]);
                    if (!eq && args[i]->sort()->is_numeric_sort() && args[j]->sort()->is_numeric_sort()) {
                        eq = (args[i]->as_const()->rational() == args[j]->as_const()->rational());
                    }
                    if (eq) return th_.false_term();
                }
            }
            return th_.true_term();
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
            if (nm == smtlib::DIVIDE && args.size() == 2 && !get_r(args[1]).is_zero()) {
                return th_.constant(get_r(args[0]).div(get_r(args[1])), rs);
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
            if (nm == smtlib::LT && args.size() == 2) return mk_b(get_r(args[0]) < get_r(args[1]));
            if (nm == smtlib::LEQ && args.size() == 2) return mk_b(get_r(args[0]) <= get_r(args[1]));
            if (nm == smtlib::GT && args.size() == 2) return mk_b(get_r(args[0]) > get_r(args[1]));
            if (nm == smtlib::GEQ && args.size() == 2) return mk_b(get_r(args[0]) >= get_r(args[1]));
        }
        auto fit = fmap.find(fn);
        if (fit != fmap.end()) {
            for (const auto& e : fit->second->entries) {
                if (e.args.size() != args.size()) continue;
                bool match = true;
                for (size_t i = 0; i < args.size(); ++i) {
                    if (e.args[i] != args[i]) { match = false; break; }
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
}

} // namespace helix::opt
