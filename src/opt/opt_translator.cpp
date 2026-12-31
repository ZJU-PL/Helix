#include "opt/opt_translator.hpp"
#include "logic/exceptions.hpp"
#include "logic/smtlib_constants.hpp"
#include "model/mbp/lra_qe.hpp"

#include <algorithm>
#include <unordered_set>

namespace helix::opt {

void OptTranslator::push() {
    scope_marks_.push_back({sort_undo_.size(), sort_sym_undo_.size(),
                            fun_undo_.size(), term_undo_.size()});
}

void OptTranslator::pop() {
    if (scope_marks_.empty()) return;
    const ScopeMark mk = scope_marks_.back();
    scope_marks_.pop_back();
    while (sort_undo_.size() > mk.sort_u) {
        sort_map_.erase(sort_undo_.back());
        sort_undo_.pop_back();
    }
    while (sort_sym_undo_.size() > mk.sort_sym_u) {
        sort_sym_map_.erase(sort_sym_undo_.back());
        sort_sym_undo_.pop_back();
    }
    while (fun_undo_.size() > mk.fun_u) {
        fun_map_.erase(fun_undo_.back());
        fun_undo_.pop_back();
    }
    while (term_undo_.size() > mk.term_u) {
        term_map_.erase(term_undo_.back());
        term_undo_.pop_back();
    }
}

Sort* OptTranslator::translate_sort(Sort* s) {
    if (!s) return nullptr;
    if (auto it = sort_map_.find(s); it != sort_map_.end()) return it->second;
    Sort* rs = s->real_sort();
    if (rs->symbol()->is_sort_variable()) {
        if (auto vit = sort_var_map_.find(rs->symbol()); vit != sort_var_map_.end()) {
            return cache_sort(s, vit->second);
        }
        Sort* np = dst_.create_sort_variable(rs->name(), rs->symbol()->sort_var_pos());
        sort_var_map_[rs->symbol()] = np;
        return cache_sort(s, np);
    }
    if (rs->is_bool_sort()) return cache_sort(s, dst_.bool_sort());
    if (rs->is_int_sort()) {
        if (!dst_.int_sort()) throw SMTLIBException("Worker logic does not support sort Int");
        return cache_sort(s, dst_.int_sort());
    }
    if (rs->is_real_sort()) {
        if (!dst_.real_sort()) throw SMTLIBException("Worker logic does not support sort Real");
        return cache_sort(s, dst_.real_sort());
    }
    if (rs->is_bitvec_sort()) return cache_sort(s, dst_.get_bitvec_sort(rs->bitvec_width()));
    if (rs->is_fp_sort()) return cache_sort(s, dst_.get_fp_sort(rs->fp_exp_width(), rs->fp_sig_width()));
    if (rs->is_rm_sort()) return cache_sort(s, dst_.get_rm_sort());
    if (rs->is_finite_field_sort()) return cache_sort(s, dst_.get_finite_field_sort(rs->ff_order()));
    if (rs->is_array_sort()) {
        Sort* ds = dst_.get_array_sort(translate_sort(rs->args()[0]), translate_sort(rs->args()[1]));
        return cache_sort(s, ds);
    }
    if (rs->symbol()->is_datatype()) {
        ensure_datatype(rs->symbol());
    } else if (!rs->symbol()->is_internal() && !dst_.lookup_sort_symbol(rs->name())) {
        dst_.declare_sort(rs->name(), rs->num_args());
    }
    std::vector<Sort*> args;
    args.reserve(rs->num_args());
    for (Sort* a : rs->args()) args.push_back(translate_sort(a));
    return cache_sort(s, dst_.get_sort(rs->name(), rs->indices(), args));
}

FunctionSymbol* OptTranslator::translate_fun(FunctionSymbol* f) {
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
    return cache_fun(f, res);
}

Term* OptTranslator::translate_term(Term* t) {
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
            // Real algebraic model values `(root-obj <poly> <1-based-idx>)` constructed inside an
            // ALL-logic worker tag `<idx>` with Int sort; adapt `<idx>` to Real when translating
            // back to a pure-Real caller logic (e.g. QF_NRA) where `dst_.int_sort()` is null.
            if (app->function()->is_uninterpreted_internal() &&
                app->function()->name() == "root-obj" &&
                app->num_params() == 2 &&
                app->param(1)->is_constant() &&
                dst_.real_sort()) {
                Term* poly = translate_term(app->param(0));
                Sort* idx_s = dst_.int_sort() ? dst_.int_sort() : dst_.real_sort();
                Sort* ro_args[2] = {dst_.real_sort(), idx_s};
                FunctionSymbol* ro_fn = dst_.get_or_create_instantiated_fun(
                    "root-obj", {}, ro_args, dst_.real_sort(),
                    FunctionSymbol::INTERNAL | FunctionSymbol::UNINTERPRETEDINTERNAL);
                Term* idx_t = dst_.numeral(app->param(1)->as_const()->rational().numerator(), idx_s);
                res = dst_.term(ro_fn, poly, idx_t);
                break;
            }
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
    if (var_map_.empty()) return cache_term(t, res);
    return res;
}

bool OptTranslator::sort_supported_in_dst(Sort* s) const {
    if (!s) return false;
    Sort* rs = s->real_sort();
    if (rs->symbol()->is_sort_variable()) return true;
    if (rs->is_bool_sort()) return true;
    if (rs->is_int_sort()) return dst_.int_sort() != nullptr;
    if (rs->is_real_sort()) return dst_.real_sort() != nullptr;
    const bool any_logic = !dst_.has_logic() || dst_.logic().name() == "ALL";
    if (rs->is_bitvec_sort()) {
        return any_logic || dst_.logic().is_bit_vector();
    }
    if (rs->is_fp_sort() || rs->is_rm_sort()) {
        return any_logic || dst_.logic().is_floating_point();
    }
    if (rs->is_string_sort() || rs->is_reglan_sort()) {
        return any_logic || dst_.logic().is_string();
    }
    if (rs->is_finite_field_sort()) {
        return any_logic || dst_.logic().is_finite_field();
    }
    if (rs->is_array_sort()) {
        if (!dst_.lookup_sort_symbol("Array")) return false;
        if (!any_logic && !dst_.logic().is_array()) return false;
        for (Sort* a : rs->args()) {
            if (!sort_supported_in_dst(a)) return false;
        }
        return true;
    }
    if (rs->symbol()->is_datatype()) {
        if (!any_logic && !dst_.logic().is_datatype()) return false;
        for (const auto& oc : rs->symbol()->dt_constructors()) {
            for (Sort* ss : oc.selector_sorts) {
                if (ss && !ss->real_sort()->symbol()->is_datatype() &&
                    !sort_supported_in_dst(ss)) {
                    return false;
                }
            }
        }
    }
    for (Sort* a : rs->args()) {
        if (!sort_supported_in_dst(a)) return false;
    }
    return true;
}

bool OptTranslator::clone_declarations() {
    bool added = false;
    const bool any_logic = !dst_.has_logic() || dst_.logic().name() == "ALL";
    for (const auto& e : src_.declared_sorts()) {
        SortSymbol* ss = e.value;
        if (ss->is_internal()) continue;
        if (ss->is_datatype()) {
            if (!any_logic && !dst_.logic().is_datatype()) continue;
            bool ok = true;
            for (const auto& oc : ss->dt_constructors()) {
                for (Sort* sel_s : oc.selector_sorts) {
                    if (sel_s && !sel_s->real_sort()->symbol()->is_datatype() &&
                        !sort_supported_in_dst(sel_s)) {
                        ok = false;
                        break;
                    }
                }
                if (!ok) break;
            }
            if (ok && ensure_datatype(ss)) added = true;
        } else if (!dst_.lookup_sort_symbol(ss->name())) {
            if (!any_logic && !dst_.logic().is_uf() && !dst_.logic().is_array()) continue;
            dst_.declare_sort(ss->name(), ss->num_params());
            added = true;
        }
    }
    for (FunctionSymbol* f : src_.all_declared_funs_order()) {
        if (f->is_constructor() || f->is_selector() || f->is_tester()) continue;
        if (f->is_uninterpreted() || f->is_defined()) {
            if (f->is_uninterpreted() && f->num_params() > 0 &&
                !any_logic && !dst_.logic().is_uf()) {
                continue;
            }
            bool ok = sort_supported_in_dst(f->return_sort());
            for (Sort* ps : f->param_sorts()) {
                if (!sort_supported_in_dst(ps)) { ok = false; break; }
            }
            if (!ok) continue;
            if (!dst_.lookup_declared_fun(f->name())) added = true;
            try {
                (void)translate_fun(f);
            } catch (const SMTLIBException&) {
                // Unused defined function may reference theory ops outside the worker logic;
                // ignore during speculative declaration cloning.
            }
        }
    }
    return added;
}


Sort* OptTranslator::cache_sort(Sort* src, Sort* dst) {
    if (sort_map_.emplace(src, dst).second) sort_undo_.push_back(src);
    return dst;
}

SortSymbol* OptTranslator::cache_sort_sym(SortSymbol* src, SortSymbol* dst) {
    if (sort_sym_map_.emplace(src, dst).second) sort_sym_undo_.push_back(src);
    return dst;
}

FunctionSymbol* OptTranslator::cache_fun(FunctionSymbol* src, FunctionSymbol* dst) {
    if (fun_map_.emplace(src, dst).second) fun_undo_.push_back(src);
    return dst;
}

Term* OptTranslator::cache_term(Term* src, Term* dst) {
    if (term_map_.emplace(src, dst).second) term_undo_.push_back(src);
    return dst;
}

bool OptTranslator::ensure_datatype(SortSymbol* ss) {
    if (!ss || !ss->is_datatype() || sort_sym_map_.count(ss)) return false;
    if (SortSymbol* existing = dst_.lookup_sort_symbol(ss->name())) {
        cache_sort_sym(ss, existing);
        return false;
    }
    SortSymbol* dst_sym = dst_.declare_datatype_symbol(ss->name(), ss->num_params());
    cache_sort_sym(ss, dst_sym);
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

bool logic_subsumes(const Logics& have, const Logics& need) noexcept {
    if (have.name() == "ALL" || have.name() == need.name()) return true;
    const uint32_t hf = have.features();
    const uint32_t nf = need.features();
    if (((nf & ~Logics::DL) & ~hf) != 0) return false;
    if ((nf & Logics::DL) != 0 && (hf & (Logics::DL | Logics::LA | Logics::NA)) == 0) return false;
    return true;
}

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
            const auto* app = t->as_app();
            const FunctionSymbol* fn = app->function();
            if (fn->is_defined() && fn->definition()) {
                stk.push_back(fn->definition());
            }
            for (Term* p : app->parameters()) stk.push_back(p);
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
    Sort* s = all_int
        ? (th.int_sort() ? th.int_sort() : th.real_sort())
        : th.real_sort();
    if (!s) {
        // Under pure BV logics (e.g. QF_BV) where Int/Real sorts are absent, synthesize
        // an equivalent unsigned BitVec penalty sum rather than dereferencing null sort.
        BigInt scale_lcm = BigInt::one();
        for (const auto& sc : softs) {
            if (sc.weight.is_zero()) continue;
            scale_lcm = BigInt::lcm(scale_lcm, sc.weight.denominator());
        }
        BigInt total = BigInt::zero();
        std::vector<std::pair<Term*, BigInt>> scaled;
        scaled.reserve(softs.size());
        for (const auto& sc : softs) {
            if (sc.weight.is_zero()) continue;
            BigInt wi = sc.weight.mul(Rational::value_of(scale_lcm)).numerator();
            if (wi.signum() <= 0) continue;
            total += wi;
            scaled.emplace_back(sc.formula, std::move(wi));
        }
        uint32_t bw = std::max<uint32_t>(1u, static_cast<uint32_t>(total.bit_length()));
        Sort* bvs = th.get_bitvec_sort(bw);
        if (!bvs) {
            throw SMTLIBException("Current logic lacks Int/Real/BitVec sort required for soft objective term");
        }
        Term* z = th.bitvec_const(BigInt::zero(), bw);
        if (scaled.empty()) return z;
        std::vector<Term*> parts;
        parts.reserve(scaled.size());
        for (const auto& [f, wi] : scaled) {
            parts.push_back(th.mk_ite(f, z, th.bitvec_const(wi, bw)));
        }
        Sort* bv2[2] = {bvs, bvs};
        FunctionSymbol* bvadd = th.get_function(smtlib::BVADD, bv2);
        Term* acc = parts[0];
        for (size_t i = 1; i < parts.size(); ++i) acc = th.term(bvadd, acc, parts[i]);
        return acc;
    }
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
                       bool use_bv_cost) {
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
                  bool use_bv_cost) {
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

std::optional<OptValue> eval_objective_val(HelixSolver& w, const OptContext::Objective& obj) {
    if (obj.kind == OptContext::ObjKind::MaxSmt) {
        if (obj.softs.empty()) return OptValue::zero();
        std::vector<Term*> ts;
        ts.reserve(obj.softs.size());
        for (const auto& sc : obj.softs) ts.push_back(sc.formula);
        auto vals = w.get_value(ts);
        if (vals.size() != obj.softs.size()) return std::nullopt;
        Term* tt = w.theory().true_term();
        Term* ft = w.theory().false_term();
        Rational cost = Rational::zero();
        for (size_t i = 0; i < obj.softs.size(); ++i) {
            if (vals[i].value == tt) continue;
            if (vals[i].value != ft) return std::nullopt;
            cost = cost.add(obj.softs[i].weight);
        }
        return OptValue::from_rational(cost);
    }
    Term* arr[1] = {obj.term};
    auto vals = w.get_value(arr);
    if (vals.empty() || !vals[0].value || !vals[0].value->is_constant()) return std::nullopt;
    Term* v = vals[0].value;
    if (v->sort()->is_bitvec_sort()) {
        return OptValue::from_rational(Rational::value_of(v->as_const()->as_bigint()));
    }
    if (v->sort()->is_numeric_sort()) {
        return OptValue::from_rational(v->as_const()->rational());
    }
    return std::nullopt;
}

OptModelSnapshot snapshot_from_maxsmt_res(const MaxSmtResult& mr) {
    OptModelSnapshot snap;
    snap.available = !mr.const_model.empty() || !mr.model_string.empty();
    snap.const_interps = mr.const_model;
    snap.model_string = mr.model_string;
    snap.func_interps = mr.func_interps;
    snap.sort_universes = mr.sort_universes;
    snap.div_zero_interps = mr.div_zero_interps;
    snap.fp_partial_interps = mr.fp_partial_interps;
    snap.unmaterialized_strings = mr.unmaterialized_strings;
    return snap;
}

// Rewrites `min x` s.t. `x >= S_j` (or `max x` s.t. `x <= S_j`), where each `S_j`
// is a 0-1 cardinality sum and `x` occurs nowhere else, into a PB/MaxSAT problem

} // namespace helix::opt
