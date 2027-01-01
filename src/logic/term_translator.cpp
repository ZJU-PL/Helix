#include "logic/term_translator.hpp"

#include "logic/exceptions.hpp"
#include "logic/smtlib_constants.hpp"
#include "smtlib2/helix_solver.hpp"
#include "theory/fp/rounding_mode.hpp"

#include <string>
#include <utility>
#include <vector>

namespace helix {

namespace {

void collect_sort_vars_rec(Sort* s, std::vector<SortSymbol*>& by_pos) {
    if (!s) return;
    SortSymbol* sym = s->symbol();
    if (sym->is_sort_variable()) {
        uint32_t pos = sym->sort_var_pos();
        if (pos >= by_pos.size()) by_pos.resize(pos + 1, nullptr);
        if (!by_pos[pos]) by_pos[pos] = sym;
        return;
    }
    for (Sort* arg : s->args()) {
        collect_sort_vars_rec(arg, by_pos);
    }
}

} // namespace

TermTranslator::TermTranslator(const Theory& src, Theory& dst, TermTranslatorOptions opts)
    : src_(src), dst_(dst), opts_(opts) {}

bool TermTranslator::term_mentions_active_bound_var(const Term* t) const {
    if (!t || bound_var_map_.empty()) return false;
    for (TermVariable* fv : t->free_vars()) {
        if (bound_var_map_.count(fv) != 0) return true;
    }
    return false;
}

void TermTranslator::register_datatype_body(SortSymbol* src_sym, SortSymbol* dst_sym) {
    std::vector<Sort*> new_params;
    std::vector<std::pair<SortSymbol*, Sort*>> prev_sort_vars;
    new_params.reserve(src_sym->dt_params().size());
    prev_sort_vars.reserve(src_sym->dt_params().size());

    for (uint32_t pi = 0; pi < src_sym->dt_params().size(); ++pi) {
        Sort* op = src_sym->dt_params()[pi];
        auto pit = sort_var_map_.find(op->symbol());
        prev_sort_vars.emplace_back(op->symbol(), pit != sort_var_map_.end() ? pit->second : nullptr);
        Sort* np = dst_.create_sort_variable(op->name(), pi);
        sort_var_map_[op->symbol()] = np;
        new_params.push_back(np);
    }

    const bool has_params = !new_params.empty();
    if (has_params) ++sort_var_depth_;

    std::vector<DataTypeConstructor> new_ctors;
    new_ctors.reserve(src_sym->dt_constructors().size());
    for (const auto& oc : src_sym->dt_constructors()) {
        DataTypeConstructor nc;
        nc.name = dst_.intern_string(oc.name);
        nc.selectors.reserve(oc.selectors.size());
        nc.selector_sorts.reserve(oc.selector_sorts.size());
        for (size_t si = 0; si < oc.selectors.size(); ++si) {
            nc.selectors.push_back(dst_.intern_string(oc.selectors[si]));
            nc.selector_sorts.push_back(translate_sort(oc.selector_sorts[si]));
        }
        new_ctors.push_back(std::move(nc));
    }

    if (has_params) --sort_var_depth_;
    for (const auto& [sym, old_s] : prev_sort_vars) {
        if (old_s) sort_var_map_[sym] = old_s;
        else sort_var_map_.erase(sym);
    }

    dst_.register_datatype_constructors(dst_sym, std::move(new_params), std::move(new_ctors));
}

void TermTranslator::ensure_datatype_cloned(SortSymbol* ss) {
    if (!ss || !ss->is_datatype() || sort_sym_map_.count(ss)) return;
    if (SortSymbol* existing = dst_.lookup_sort_symbol(ss->name())) {
        sort_sym_map_[ss] = existing;
        return;
    }
    SortSymbol* dst_sym = dst_.declare_datatype_symbol(ss->name(), ss->num_params());
    sort_sym_map_[ss] = dst_sym;
    register_datatype_body(ss, dst_sym);
}

void TermTranslator::ensure_defined_sort_cloned(SortSymbol* ss) {
    if (!ss || !ss->is_defined() || ss->is_internal() || sort_sym_map_.count(ss)) return;
    if (SortSymbol* existing = dst_.lookup_sort_symbol(ss->name())) {
        sort_sym_map_[ss] = existing;
        return;
    }

    const uint32_t arity = ss->num_params();
    std::vector<SortSymbol*> src_vars_by_pos(arity, nullptr);
    collect_sort_vars_rec(ss->definition(), src_vars_by_pos);

    std::vector<Sort*> dst_params;
    dst_params.reserve(arity);
    std::vector<std::pair<SortSymbol*, Sort*>> prev_sort_vars;
    prev_sort_vars.reserve(arity);

    for (uint32_t pi = 0; pi < arity; ++pi) {
        SortSymbol* src_sv = (pi < src_vars_by_pos.size()) ? src_vars_by_pos[pi] : nullptr;
        std::string fallback_name;
        std::string_view vname;
        if (src_sv) {
            vname = src_sv->name();
            auto pit = sort_var_map_.find(src_sv);
            prev_sort_vars.emplace_back(src_sv, pit != sort_var_map_.end() ? pit->second : nullptr);
        } else {
            fallback_name = "T" + std::to_string(pi);
            vname = fallback_name;
        }
        Sort* np = dst_.create_sort_variable(vname, pi);
        if (src_sv) sort_var_map_[src_sv] = np;
        dst_params.push_back(np);
    }

    if (arity > 0) ++sort_var_depth_;
    Sort* dst_def = translate_sort(ss->definition());
    if (arity > 0) --sort_var_depth_;

    for (const auto& [sym, old_s] : prev_sort_vars) {
        if (old_s) sort_var_map_[sym] = old_s;
        else sort_var_map_.erase(sym);
    }

    dst_.define_sort(ss->name(), dst_params, dst_def);
    sort_sym_map_[ss] = dst_.lookup_sort_symbol(ss->name());
}

Sort* TermTranslator::translate_sort(Sort* s) {
    if (!s) return nullptr;
    if (sort_var_depth_ == 0) {
        if (auto it = sort_map_.find(s); it != sort_map_.end()) return it->second;
    }

    // Sort variable directly on `s`.
    if (s->symbol()->is_sort_variable()) {
        if (auto vit = sort_var_map_.find(s->symbol()); vit != sort_var_map_.end()) {
            return vit->second;
        }
        Sort* np = dst_.create_sort_variable(s->name(), s->symbol()->sort_var_pos());
        sort_var_map_[s->symbol()] = np;
        return np;
    }

    // Preserve user-defined sort aliases (`define-sort`) when enabled.
    if (opts_.preserve_defined_sorts && s->symbol()->is_defined() && !s->symbol()->is_internal()) {
        ensure_defined_sort_cloned(s->symbol());
        std::vector<Sort*> dst_args;
        dst_args.reserve(s->num_args());
        for (Sort* a : s->args()) dst_args.push_back(translate_sort(a));
        Sort* res = dst_.get_sort(s->name(), s->indices(), dst_args);
        if (sort_var_depth_ == 0) sort_map_[s] = res;
        return res;
    }

    Sort* rs = s->real_sort();
    auto cache_ret = [&](Sort* res) -> Sort* {
        if (sort_var_depth_ == 0) sort_map_[s] = res;
        return res;
    };

    if (rs->symbol()->is_sort_variable()) {
        if (auto vit = sort_var_map_.find(rs->symbol()); vit != sort_var_map_.end()) {
            return vit->second;
        }
        Sort* np = dst_.create_sort_variable(rs->name(), rs->symbol()->sort_var_pos());
        sort_var_map_[rs->symbol()] = np;
        return np;
    }
    if (rs->is_bool_sort()) return cache_ret(dst_.bool_sort());
    if (rs->is_int_sort()) {
        if (Sort* is = dst_.int_sort()) return cache_ret(is);
        if (SortSymbol* sym = dst_.lookup_sort_symbol(smtlib::INT)) {
            return cache_ret(dst_.get_sort(sym, {}, {}));
        }
        SortSymbol* sym = dst_.declare_internal_sort(
            smtlib::INT, 0, SortSymbol::FLAG_INTERNAL | SortSymbol::FLAG_NUMERIC | SortSymbol::FLAG_INFINITE);
        return cache_ret(dst_.get_sort(sym, {}, {}));
    }
    if (rs->is_real_sort()) {
        if (Sort* r = dst_.real_sort()) return cache_ret(r);
        if (SortSymbol* sym = dst_.lookup_sort_symbol(smtlib::REAL)) {
            return cache_ret(dst_.get_sort(sym, {}, {}));
        }
        SortSymbol* sym = dst_.declare_internal_sort(
            smtlib::REAL, 0, SortSymbol::FLAG_INTERNAL | SortSymbol::FLAG_NUMERIC | SortSymbol::FLAG_INFINITE);
        return cache_ret(dst_.get_sort(sym, {}, {}));
    }
    if (rs->is_bitvec_sort()) return cache_ret(dst_.get_bitvec_sort(rs->bitvec_width()));
    if (rs->is_fp_sort()) return cache_ret(dst_.get_fp_sort(rs->fp_exp_width(), rs->fp_sig_width()));
    if (rs->is_rm_sort()) return cache_ret(dst_.get_rm_sort());
    if (rs->is_finite_field_sort()) return cache_ret(dst_.get_finite_field_sort(rs->ff_order()));
    if (rs->is_string_sort()) return cache_ret(dst_.get_string_sort());
    if (rs->is_reglan_sort()) return cache_ret(dst_.get_reglan_sort());
    if (rs->is_array_sort()) {
        Sort* idx = translate_sort(rs->args()[0]);
        Sort* elem = translate_sort(rs->args()[1]);
        return cache_ret(dst_.get_array_sort(idx, elem));
    }

    if (rs->symbol()->is_datatype()) {
        ensure_datatype_cloned(rs->symbol());
    } else if (!rs->symbol()->is_internal() && !dst_.lookup_sort_symbol(rs->name())) {
        dst_.declare_sort(rs->name(), rs->symbol()->num_params());
    }

    std::vector<Sort*> args;
    args.reserve(rs->num_args());
    for (Sort* a : rs->args()) args.push_back(translate_sort(a));
    return cache_ret(dst_.get_sort(rs->name(), rs->indices(), args));
}

FunctionSymbol* TermTranslator::translate_fun(FunctionSymbol* f) {
    if (!f) return nullptr;
    if (auto it = fun_map_.find(f); it != fun_map_.end()) return it->second;

    std::vector<Sort*> ps;
    ps.reserve(f->num_params());
    for (Sort* s : f->param_sorts()) ps.push_back(translate_sort(s));
    Sort* ret = translate_sort(f->return_sort());

    FunctionSymbol* res = nullptr;
    if (f->is_model_value()) {
        res = dst_.get_or_create_model_value(f->name(), ret);
    } else if (f->is_intern() && ps.empty() && ret->real_sort()->is_rm_sort()) {
        fp::RoundingMode rm;
        if (fp::parse_rm_name(f->name(), rm)) {
            res = dst_.rm_const(rm)->function();
        } else {
            res = dst_.get_function_with_result(f->name(), f->indices(), ret, ps);
        }
    } else if (f->is_special_relation()) {
        if (Theory::special_relation_kind(f) == Theory::SpecialRelationKind::TransitiveClosure) {
            FunctionSymbol* src_base = src_.get_tc_base_relation(f);
            FunctionSymbol* dst_base = translate_fun(src_base);
            res = dst_.mk_transitive_closure(dst_base);
        } else {
            res = dst_.get_function_with_result(f->name(), f->indices(), ret, ps);
        }
    } else if (f->is_constructor() || f->is_selector() || f->is_tester()) {
        res = dst_.get_function_with_result(f->name(), f->indices(), ret, ps);
    } else if (!f->is_intern()) {
        res = dst_.lookup_declared_fun(f->name());
        if (!res || !res->matches_signature(f->name(), f->indices(), ps, ret)) {
            if (f->is_defined()) {
                std::vector<TermVariable*> dvars;
                std::vector<std::pair<TermVariable*, Term*>> prev_bound;
                dvars.reserve(f->definition_vars().size());
                prev_bound.reserve(f->definition_vars().size());
                for (TermVariable* v : f->definition_vars()) {
                    auto bit = bound_var_map_.find(v);
                    prev_bound.emplace_back(v, bit != bound_var_map_.end() ? bit->second : nullptr);
                    TermVariable* nv = dst_.create_term_variable(v->name(), translate_sort(v->sort()));
                    bound_var_map_[v] = nv;
                    dvars.push_back(nv);
                }
                ++binder_depth_;
                Term* body = translate_term(f->definition());
                --binder_depth_;
                for (const auto& [v, old_t] : prev_bound) {
                    if (old_t) bound_var_map_[v] = old_t;
                    else bound_var_map_.erase(v);
                }
                if (!res) {
                    res = dst_.define_fun(f->name(), dvars, ret, body);
                } else {
                    res = dst_.get_or_create_instantiated_fun(f->name(), f->indices(), ps, ret, f->flags());
                }
            } else if (!res) {
                res = dst_.declare_fun(f->name(), ps, ret);
            } else {
                res = dst_.get_or_create_instantiated_fun(f->name(), f->indices(), ps, ret, f->flags());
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

Term* TermTranslator::translate_term(Term* t) {
    if (!t) return nullptr;

    // Variables check active lexical binders first so bound vars are never shadowed
    // by free variable bindings or pinned terms.
    if (t->is_variable()) {
        auto* tv = t->as_var();
        if (auto bit = bound_var_map_.find(tv); bit != bound_var_map_.end()) {
            return bit->second;
        }
        if (auto pit = pinned_terms_.find(t); pit != pinned_terms_.end()) {
            return pit->second;
        }
        if (auto vtit = var_term_map_.find(tv); vtit != var_term_map_.end()) {
            return vtit->second;
        }
        if (auto vit = var_map_.find(tv); vit != var_map_.end()) {
            return vit->second;
        }
        TermVariable* nv = dst_.create_term_variable(tv->name(), translate_sort(tv->sort()));
        var_map_[tv] = nv;
        return nv;
    }

    if (auto pit = pinned_terms_.find(t); pit != pinned_terms_.end()) {
        if (binder_depth_ == 0 || !term_mentions_active_bound_var(t)) {
            return pit->second;
        }
    }

    if (binder_depth_ == 0) {
        if (auto it = term_map_.find(t); it != term_map_.end()) {
            return it->second;
        }
    }

    Term* res = nullptr;
    switch (t->kind()) {
        case TermKind::Variable:
            // Handled above.
            break;

        case TermKind::Constant: {
            auto* ct = t->as_const();
            Sort* ds = translate_sort(ct->sort());
            switch (ct->const_kind()) {
                case ConstantKind::BitVec:
                    res = dst_.bitvec_const(ct->as_bigint(), ds->real_sort()->bitvec_width());
                    break;
                case ConstantKind::FloatingPoint:
                    res = dst_.fp_const(ct->as_bigint(),
                                        ds->real_sort()->fp_exp_width(),
                                        ds->real_sort()->fp_sig_width());
                    break;
                case ConstantKind::FiniteField:
                    res = dst_.ff_const(ct->as_bigint(), ds->real_sort()->ff_order());
                    break;
                case ConstantKind::String:
                    res = dst_.string_lit(ct->raw_string());
                    break;
                case ConstantKind::Numeral:
                    res = dst_.numeral(ct->as_bigint(), ds);
                    break;
                case ConstantKind::Decimal:
                    res = (!ct->raw_string().empty() && dst_.real_sort())
                              ? dst_.decimal(ct->raw_string())
                              : dst_.constant(ct->rational(), ds);
                    break;
                case ConstantKind::RationalVal:
                    res = dst_.constant(ct->rational(), ds);
                    break;
            }
            break;
        }

        case TermKind::Application: {
            auto* app = t->as_app();
            FunctionSymbol* sf = app->function();

            // Optional direct beta-expansion of `define-fun` calls (unless explicitly bound).
            if (opts_.expand_defined_funs && sf->is_defined() && fun_map_.find(sf) == fun_map_.end() &&
                sf->definition_vars().size() == app->num_params()) {
                std::vector<Term*> args;
                args.reserve(app->num_params());
                for (Term* p : app->parameters()) args.push_back(translate_term(p));

                auto def_vars = sf->definition_vars();
                std::vector<std::pair<TermVariable*, Term*>> prev_bound;
                prev_bound.reserve(def_vars.size());
                for (size_t i = 0; i < def_vars.size(); ++i) {
                    TermVariable* v = def_vars[i];
                    auto bit = bound_var_map_.find(v);
                    prev_bound.emplace_back(v, bit != bound_var_map_.end() ? bit->second : nullptr);
                    bound_var_map_[v] = args[i];
                }
                ++binder_depth_;
                res = translate_term(sf->definition());
                --binder_depth_;
                for (const auto& [v, old_t] : prev_bound) {
                    if (old_t) bound_var_map_[v] = old_t;
                    else bound_var_map_.erase(v);
                }
                break;
            }

            FunctionSymbol* df = translate_fun(sf);
            std::vector<Term*> args;
            args.reserve(app->num_params());
            for (Term* p : app->parameters()) args.push_back(translate_term(p));
            res = dst_.term(df, args);
            break;
        }

        case TermKind::Let: {
            auto* lt = t->as_let();
            // Parallel evaluation of binding values in outer scope.
            std::vector<Term*> vals;
            vals.reserve(lt->values().size());
            for (Term* v : lt->values()) vals.push_back(translate_term(v));

            std::vector<TermVariable*> nvars;
            std::vector<std::pair<TermVariable*, Term*>> prev_bound;
            nvars.reserve(lt->variables().size());
            prev_bound.reserve(lt->variables().size());
            for (TermVariable* v : lt->variables()) {
                auto bit = bound_var_map_.find(v);
                prev_bound.emplace_back(v, bit != bound_var_map_.end() ? bit->second : nullptr);
                TermVariable* nv = dst_.create_term_variable(v->name(), translate_sort(v->sort()));
                bound_var_map_[v] = nv;
                nvars.push_back(nv);
            }
            ++binder_depth_;
            Term* sub = translate_term(lt->subterm());
            --binder_depth_;
            for (const auto& [v, old_t] : prev_bound) {
                if (old_t) bound_var_map_[v] = old_t;
                else bound_var_map_.erase(v);
            }
            res = dst_.let(nvars, vals, sub);
            break;
        }

        case TermKind::Quantified: {
            auto* q = t->as_quant();
            std::vector<TermVariable*> nvars;
            std::vector<std::pair<TermVariable*, Term*>> prev_bound;
            nvars.reserve(q->variables().size());
            prev_bound.reserve(q->variables().size());
            for (TermVariable* v : q->variables()) {
                auto bit = bound_var_map_.find(v);
                prev_bound.emplace_back(v, bit != bound_var_map_.end() ? bit->second : nullptr);
                TermVariable* nv = dst_.create_term_variable(v->name(), translate_sort(v->sort()));
                bound_var_map_[v] = nv;
                nvars.push_back(nv);
            }
            ++binder_depth_;
            Term* body = translate_term(q->subformula());
            --binder_depth_;
            for (const auto& [v, old_t] : prev_bound) {
                if (old_t) bound_var_map_[v] = old_t;
                else bound_var_map_.erase(v);
            }
            res = dst_.quantified_formula(q->quantifier(), nvars, body);
            break;
        }

        case TermKind::Annotated: {
            auto* an = t->as_annot();
            Term* sub = translate_term(an->subterm());
            if (!opts_.preserve_annotations) {
                res = sub;
                break;
            }
            std::vector<Annotation> nannots;
            nannots.reserve(an->annotations().size());
            for (const Annotation& a : an->annotations()) {
                Annotation na;
                na.key = dst_.intern_string(a.key);
                if (std::holds_alternative<std::monostate>(a.value)) {
                    na.value = std::monostate{};
                } else if (const auto* b = std::get_if<bool>(&a.value)) {
                    na.value = *b;
                } else if (const auto* sv = std::get_if<std::string_view>(&a.value)) {
                    na.value = dst_.intern_string(*sv);
                } else if (const auto* at = std::get_if<Term*>(&a.value)) {
                    na.value = translate_term(*at);
                } else if (const auto* svs = std::get_if<std::vector<std::string_view>>(&a.value)) {
                    std::vector<std::string_view> copy;
                    copy.reserve(svs->size());
                    for (std::string_view item : *svs) copy.push_back(dst_.intern_string(item));
                    na.value = std::move(copy);
                } else if (const auto* ts = std::get_if<std::vector<Term*>>(&a.value)) {
                    std::vector<Term*> copy;
                    copy.reserve(ts->size());
                    for (Term* item : *ts) copy.push_back(translate_term(item));
                    na.value = std::move(copy);
                }
                nannots.push_back(std::move(na));
            }
            res = dst_.annotated_term(nannots, sub);
            break;
        }

        case TermKind::Lambda: {
            auto* l = t->as_lambda();
            std::vector<TermVariable*> nvars;
            std::vector<std::pair<TermVariable*, Term*>> prev_bound;
            nvars.reserve(l->variables().size());
            prev_bound.reserve(l->variables().size());
            for (TermVariable* v : l->variables()) {
                auto bit = bound_var_map_.find(v);
                prev_bound.emplace_back(v, bit != bound_var_map_.end() ? bit->second : nullptr);
                TermVariable* nv = dst_.create_term_variable(v->name(), translate_sort(v->sort()));
                bound_var_map_[v] = nv;
                nvars.push_back(nv);
            }
            ++binder_depth_;
            Term* sub = translate_term(l->subterm());
            --binder_depth_;
            for (const auto& [v, old_t] : prev_bound) {
                if (old_t) bound_var_map_[v] = old_t;
                else bound_var_map_.erase(v);
            }
            res = dst_.lambda(nvars, sub);
            break;
        }

        case TermKind::Match: {
            auto* m = t->as_match();
            Term* nd = translate_term(m->data_term());
            std::vector<MatchTerm::Case> ncases;
            ncases.reserve(m->cases().size());
            for (const auto& c : m->cases()) {
                MatchTerm::Case nc;
                nc.constructor = c.constructor ? translate_fun(c.constructor) : nullptr;
                std::vector<std::pair<TermVariable*, Term*>> prev_bound;
                nc.vars.reserve(c.vars.size());
                prev_bound.reserve(c.vars.size());
                for (TermVariable* v : c.vars) {
                    auto bit = bound_var_map_.find(v);
                    prev_bound.emplace_back(v, bit != bound_var_map_.end() ? bit->second : nullptr);
                    TermVariable* nv = dst_.create_term_variable(v->name(), translate_sort(v->sort()));
                    bound_var_map_[v] = nv;
                    nc.vars.push_back(nv);
                }
                ++binder_depth_;
                nc.body = translate_term(c.body);
                --binder_depth_;
                for (const auto& [v, old_t] : prev_bound) {
                    if (old_t) bound_var_map_[v] = old_t;
                    else bound_var_map_.erase(v);
                }
                ncases.push_back(std::move(nc));
            }
            res = dst_.match(nd, ncases);
            break;
        }
    }

    if (binder_depth_ == 0) {
        term_map_[t] = res;
    }
    return res;
}

void TermTranslator::clone_declarations() {
    std::vector<std::pair<SortSymbol*, SortSymbol*>> pending_dts;
    std::vector<SortSymbol*> defined_sorts;

    // Pass 1a: declare uninterpreted sorts and all datatype sort symbols first
    // (supporting mutually recursive datatypes).
    for (const auto& e : src_.declared_sorts()) {
        SortSymbol* ss = e.value;
        if (!ss || ss->is_internal()) continue;
        if (ss->is_defined()) {
            defined_sorts.push_back(ss);
            continue;
        }
        if (ss->is_datatype()) {
            if (sort_sym_map_.count(ss)) continue;
            if (SortSymbol* existing = dst_.lookup_sort_symbol(ss->name())) {
                sort_sym_map_[ss] = existing;
            } else {
                SortSymbol* dst_sym = dst_.declare_datatype_symbol(ss->name(), ss->num_params());
                sort_sym_map_[ss] = dst_sym;
                pending_dts.emplace_back(ss, dst_sym);
            }
        } else if (!dst_.lookup_sort_symbol(ss->name())) {
            dst_.declare_sort(ss->name(), ss->num_params());
        }
    }

    // Pass 1b: register constructors for newly declared datatypes.
    for (const auto& [src_sym, dst_sym] : pending_dts) {
        register_datatype_body(src_sym, dst_sym);
    }

    // Pass 1c: clone defined sort aliases (both 0-ary and parametric).
    if (opts_.preserve_defined_sorts) {
        for (SortSymbol* ds : defined_sorts) {
            ensure_defined_sort_cloned(ds);
        }
    }

    // Pass 2: clone declared and (unless expanding) defined functions in declaration order.
    for (FunctionSymbol* fs : src_.all_declared_funs_order()) {
        if (!fs || fs->is_constructor() || fs->is_selector() || fs->is_tester()) continue;
        if (fs->is_defined()) {
            if (!opts_.expand_defined_funs) {
                (void)translate_fun(fs);
            }
        } else if (fs->is_uninterpreted()) {
            (void)translate_fun(fs);
        }
    }
}

void clone_declarations(const Theory& src, HelixSolver& dst_solver, TermTranslatorOptions opts) {
    if (!dst_solver.theory().has_logic()) {
        dst_solver.set_logic(src.has_logic() ? src.logic().name() : "ALL");
    }
    TermTranslator tr(src, dst_solver.theory(), opts);
    tr.clone_declarations();
}

} // namespace helix
