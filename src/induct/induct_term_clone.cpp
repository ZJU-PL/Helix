#include "induct/induct_term_clone.hpp"

#include "logic/exceptions.hpp"
#include "logic/function_symbol.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"

#include <string>
#include <vector>

namespace helix::induct {

Sort* TermCloner::clone_sort(Sort* s) {
    if (!s) return nullptr;
    Sort* rs = s->real_sort();
    if (auto it = sort_cache_.find(rs); it != sort_cache_.end()) return it->second;

    std::vector<Sort*> cargs;
    cargs.reserve(rs->num_args());
    for (Sort* a : rs->args()) {
        cargs.push_back(clone_sort(a));
    }
    Sort* res = dst_.get_sort(rs->name(), rs->indices(), cargs);
    sort_cache_[rs] = res;
    if (s != rs) sort_cache_[s] = res;
    return res;
}

FunctionSymbol* TermCloner::clone_fun(FunctionSymbol* fn) {
    if (!fn) return nullptr;
    if (auto it = fun_cache_.find(fn); it != fun_cache_.end()) return it->second;

    std::vector<Sort*> p_sorts;
    p_sorts.reserve(fn->num_params());
    for (Sort* ps : fn->param_sorts()) {
        p_sorts.push_back(clone_sort(ps));
    }
    Sort* ret_sort = clone_sort(fn->return_sort());

    FunctionSymbol* res = nullptr;

    // 1. Model value symbol (e.g. @0)
    if (fn->is_model_value()) {
        res = dst_.get_or_create_model_value(fn->name(), ret_sort);
        fun_cache_[fn] = res;
        return res;
    }

    // 2. User-defined function (`define-fun`)
    if (fn->is_defined() && fn->definition()) {
        // Check if already declared/defined in dst
        if (FunctionSymbol* existing = dst_.lookup_declared_fun(fn->name());
            existing && existing->matches_signature(fn->name(), fn->indices(), p_sorts, ret_sort)) {
            fun_cache_[fn] = existing;
            return existing;
        }
        std::vector<TermVariable*> cparams;
        cparams.reserve(fn->definition_vars().size());
        std::unordered_map<TermVariable*, TermVariable*> bmap;
        for (TermVariable* tv : fn->definition_vars()) {
            TermVariable* ctv = dst_.create_fresh_term_variable(tv->name(), clone_sort(tv->sort()));
            cparams.push_back(ctv);
            bmap[tv] = ctv;
        }
        Term* cdef = clone_term_rec(fn->definition(), bmap);
        res = dst_.define_fun(fn->name(), cparams, ret_sort, cdef);
        fun_cache_[fn] = res;
        return res;
    }

    // 3. Datatype constructor / selector / tester or internal/indexed operator
    if (fn->is_intern() || fn->is_constructor() || fn->is_selector() || fn->is_tester()) {
        // Uninterpreted internal aux function (e.g., fresh Skolem created by parent)
        if (fn->is_uninterpreted_internal()) {
            res = dst_.get_or_create_instantiated_fun(
                fn->name(), fn->indices(), p_sorts, ret_sort, fn->flags());
            fun_cache_[fn] = res;
            return res;
        }
        if (fn->is_return_overload() || fn->is_constructor()) {
            res = dst_.get_function_with_result(fn->name(), fn->indices(), ret_sort, p_sorts);
        }
        if (!res) {
            res = dst_.get_function_with_result(fn->name(), fn->indices(), nullptr, p_sorts);
        }
        if (!res) {
            res = dst_.get_function_with_result(fn->name(), fn->indices(), ret_sort, p_sorts);
        }
        if (res) {
            fun_cache_[fn] = res;
            return res;
        }
    }

    // 4. Uninterpreted function / fresh induction Skolem constant
    if (fn->indices().empty()) {
        res = dst_.get_function_with_result(fn->name(), {}, nullptr, p_sorts);
        if (res && !res->return_sort()->equals_sort(ret_sort)) {
            res = dst_.get_function_with_result(fn->name(), {}, ret_sort, p_sorts);
        }
        if (!res) {
            res = dst_.declare_fun(fn->name(), p_sorts, ret_sort);
        }
    } else {
        res = dst_.get_or_create_instantiated_fun(
            fn->name(), fn->indices(), p_sorts, ret_sort, fn->flags());
    }

    fun_cache_[fn] = res;
    return res;
}

Term* TermCloner::clone_term(Term* t) {
    if (!t) return nullptr;
    std::unordered_map<TermVariable*, TermVariable*> bmap;
    return clone_term_rec(t, bmap);
}

Term* TermCloner::clone_term_rec(Term* t, std::unordered_map<TermVariable*, TermVariable*>& bmap) {
    if (!t) return nullptr;

    const bool use_cache = bmap.empty();
    if (use_cache) {
        if (auto it = closed_term_cache_.find(t); it != closed_term_cache_.end()) {
            return it->second;
        }
    }

    Term* res = nullptr;
    switch (t->kind()) {
        case TermKind::Constant: {
            const auto* c = t->as_const();
            Sort* cs = clone_sort(c->sort());
            switch (c->const_kind()) {
                case ConstantKind::Numeral:
                    res = dst_.numeral(c->as_bigint(), cs);
                    break;
                case ConstantKind::Decimal:
                    res = dst_.decimal(c->raw_string());
                    break;
                case ConstantKind::RationalVal:
                    res = dst_.constant(c->rational(), cs);
                    break;
                case ConstantKind::BitVec:
                    res = dst_.bitvec_const(c->as_bigint(), cs->bitvec_width());
                    break;
                case ConstantKind::FloatingPoint:
                    res = dst_.fp_const(c->as_bigint(), cs->fp_exp_width(), cs->fp_sig_width());
                    break;
                case ConstantKind::FiniteField:
                    res = dst_.ff_const(c->as_bigint(), cs->ff_order());
                    break;
                case ConstantKind::String:
                    res = dst_.string_lit(c->raw_string());
                    break;
            }
            break;
        }

        case TermKind::Variable: {
            auto* tv = t->as_var();
            if (auto it = bmap.find(tv); it != bmap.end()) {
                res = it->second;
            } else {
                res = dst_.create_fresh_term_variable(tv->name(), clone_sort(tv->sort()));
            }
            break;
        }

        case TermKind::Application: {
            auto* app = t->as_app();
            FunctionSymbol* cfn = clone_fun(app->function());
            std::vector<Term*> cargs;
            cargs.reserve(app->num_params());
            for (Term* p : app->parameters()) {
                cargs.push_back(clone_term_rec(p, bmap));
            }
            res = dst_.term(cfn, cargs);
            break;
        }

        case TermKind::Annotated: {
            // Drop :named / non-semantic annotations in induction subgoals; keep subterm clean.
            res = clone_term_rec(t->as_annot()->subterm(), bmap);
            break;
        }

        case TermKind::Let: {
            auto* lt = t->as_let();
            std::vector<Term*> cvals;
            cvals.reserve(lt->values().size());
            for (Term* v : lt->values()) {
                cvals.push_back(clone_term_rec(v, bmap));
            }
            std::vector<TermVariable*> cvars;
            std::vector<std::pair<TermVariable*, TermVariable*>> saved;
            cvars.reserve(lt->variables().size());
            for (TermVariable* tv : lt->variables()) {
                TermVariable* ctv = dst_.create_fresh_term_variable(tv->name(), clone_sort(tv->sort()));
                cvars.push_back(ctv);
                auto it = bmap.find(tv);
                saved.emplace_back(tv, it == bmap.end() ? nullptr : it->second);
                bmap[tv] = ctv;
            }
            Term* csub = clone_term_rec(lt->subterm(), bmap);
            for (const auto& [k, old] : saved) {
                if (old) bmap[k] = old;
                else bmap.erase(k);
            }
            res = dst_.let(cvars, cvals, csub);
            break;
        }

        case TermKind::Quantified: {
            auto* q = t->as_quant();
            std::vector<TermVariable*> cvars;
            std::vector<std::pair<TermVariable*, TermVariable*>> saved;
            cvars.reserve(q->variables().size());
            for (TermVariable* tv : q->variables()) {
                TermVariable* ctv = dst_.create_fresh_term_variable(tv->name(), clone_sort(tv->sort()));
                cvars.push_back(ctv);
                auto it = bmap.find(tv);
                saved.emplace_back(tv, it == bmap.end() ? nullptr : it->second);
                bmap[tv] = ctv;
            }
            Term* csub = clone_term_rec(q->subformula(), bmap);
            for (const auto& [k, old] : saved) {
                if (old) bmap[k] = old;
                else bmap.erase(k);
            }
            res = dst_.quantified_formula(q->quantifier(), cvars, csub);
            break;
        }

        case TermKind::Lambda: {
            auto* lam = t->as_lambda();
            std::vector<TermVariable*> cvars;
            std::vector<std::pair<TermVariable*, TermVariable*>> saved;
            cvars.reserve(lam->variables().size());
            for (TermVariable* tv : lam->variables()) {
                TermVariable* ctv = dst_.create_fresh_term_variable(tv->name(), clone_sort(tv->sort()));
                cvars.push_back(ctv);
                auto it = bmap.find(tv);
                saved.emplace_back(tv, it == bmap.end() ? nullptr : it->second);
                bmap[tv] = ctv;
            }
            Term* csub = clone_term_rec(lam->subterm(), bmap);
            for (const auto& [k, old] : saved) {
                if (old) bmap[k] = old;
                else bmap.erase(k);
            }
            res = dst_.lambda(cvars, csub);
            break;
        }

        case TermKind::Match: {
            auto* m = t->as_match();
            Term* cdata = clone_term_rec(m->data_term(), bmap);
            std::vector<MatchTerm::Case> ccases;
            ccases.reserve(m->cases().size());
            for (const auto& mc : m->cases()) {
                MatchTerm::Case ncase;
                ncase.constructor = mc.constructor ? clone_fun(mc.constructor) : nullptr;
                std::vector<std::pair<TermVariable*, TermVariable*>> saved;
                ncase.vars.reserve(mc.vars.size());
                for (TermVariable* tv : mc.vars) {
                    TermVariable* ctv = dst_.create_fresh_term_variable(tv->name(), clone_sort(tv->sort()));
                    ncase.vars.push_back(ctv);
                    auto it = bmap.find(tv);
                    saved.emplace_back(tv, it == bmap.end() ? nullptr : it->second);
                    bmap[tv] = ctv;
                }
                ncase.body = clone_term_rec(mc.body, bmap);
                for (const auto& [k, old] : saved) {
                    if (old) bmap[k] = old;
                    else bmap.erase(k);
                }
                ccases.push_back(std::move(ncase));
            }
            res = dst_.match(cdata, ccases);
            break;
        }
    }

    if (use_cache && res) {
        closed_term_cache_[t] = res;
    }
    return res;
}

} // namespace helix::induct
