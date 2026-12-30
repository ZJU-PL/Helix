#include "opt/opt_context.hpp"
#include "logic/exceptions.hpp"
#include "logic/formula_features.hpp"
#include "logic/pb_utils.hpp"
#include "logic/print_term.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"
#include "model/mbp/lra_qe.hpp"
#include "opt/bv_box_parallel.hpp"
#include "opt/sat_maxsat.hpp"

#include <atomic>
#include <chrono>
#include <fstream>
#include <iostream>
#include <limits>
#include <sstream>
#include <unordered_set>

namespace helix::opt {

namespace {

// Scope-aware memoized deep translator between two independent Theory arenas (used
// internally by OptContext to isolate each worker HelixSolver without depending on
// helix_api). `push()`/`pop()` stay in lockstep with `dst_.push()`/`dst_.pop()` so
// scoped declarations rolled back in `dst_` never leave stale entries in the caches.
class OptTranslator {
public:
    OptTranslator(Theory& src, Theory& dst) : src_(src), dst_(dst) {}

    void push() {
        scope_marks_.push_back({sort_undo_.size(), sort_sym_undo_.size(),
                                fun_undo_.size(), term_undo_.size()});
    }

    void pop() {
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

    Sort* translate_sort(Sort* s) {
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
        return cache_fun(f, res);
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
        if (var_map_.empty()) return cache_term(t, res);
        return res;
    }

    bool sort_supported_in_dst(Sort* s) const {
        if (!s) return false;
        Sort* rs = s->real_sort();
        if (rs->symbol()->is_sort_variable()) return true;
        if (rs->is_bool_sort()) return true;
        if (rs->is_int_sort()) return dst_.int_sort() != nullptr;
        if (rs->is_real_sort()) return dst_.real_sort() != nullptr;
        if (rs->is_bitvec_sort() || rs->is_fp_sort() || rs->is_rm_sort() ||
            rs->is_string_sort() || rs->is_reglan_sort() || rs->is_finite_field_sort()) {
            return true;
        }
        if (rs->symbol()->is_datatype()) {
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

    bool clone_declarations() {
        bool added = false;
        for (const auto& e : src_.declared_sorts()) {
            SortSymbol* ss = e.value;
            if (ss->is_internal()) continue;
            if (ss->is_datatype()) {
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
                dst_.declare_sort(ss->name(), ss->num_params());
                added = true;
            }
        }
        for (FunctionSymbol* f : src_.all_declared_funs_order()) {
            if (f->is_constructor() || f->is_selector() || f->is_tester()) continue;
            if (f->is_uninterpreted() || f->is_defined()) {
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

private:
    struct ScopeMark {
        size_t sort_u = 0;
        size_t sort_sym_u = 0;
        size_t fun_u = 0;
        size_t term_u = 0;
    };

    Sort* cache_sort(Sort* src, Sort* dst) {
        if (sort_map_.emplace(src, dst).second) sort_undo_.push_back(src);
        return dst;
    }

    SortSymbol* cache_sort_sym(SortSymbol* src, SortSymbol* dst) {
        if (sort_sym_map_.emplace(src, dst).second) sort_sym_undo_.push_back(src);
        return dst;
    }

    FunctionSymbol* cache_fun(FunctionSymbol* src, FunctionSymbol* dst) {
        if (fun_map_.emplace(src, dst).second) fun_undo_.push_back(src);
        return dst;
    }

    Term* cache_term(Term* src, Term* dst) {
        if (term_map_.emplace(src, dst).second) term_undo_.push_back(src);
        return dst;
    }

    bool ensure_datatype(SortSymbol* ss) {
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

    Theory& src_;
    Theory& dst_;
    std::unordered_map<Sort*, Sort*> sort_map_;
    std::unordered_map<SortSymbol*, SortSymbol*> sort_sym_map_;
    std::unordered_map<SortSymbol*, Sort*> sort_var_map_;
    std::unordered_map<FunctionSymbol*, FunctionSymbol*> fun_map_;
    std::unordered_map<Term*, Term*> term_map_;
    std::unordered_map<TermVariable*, TermVariable*> var_map_;
    std::vector<Sort*> sort_undo_;
    std::vector<SortSymbol*> sort_sym_undo_;
    std::vector<FunctionSymbol*> fun_undo_;
    std::vector<Term*> term_undo_;
    std::vector<ScopeMark> scope_marks_;
};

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

// ---------------------------------------------------------------------------
// 0-1 LIA sum (pb_sum) & min-max-of-sums rewriting
// ---------------------------------------------------------------------------

bool extract_const_rational(Term* t, Rational& out) {
    if (!t) return false;
    while (t->is_annotated()) t = t->as_annot()->subterm();
    if (t->is_constant() && t->sort()->is_numeric_sort()) {
        out = t->as_const()->rational();
        return true;
    }
    if (!t->is_application()) return false;
    auto* app = t->as_app();
    std::string_view nm = app->function()->name();
    auto ps = app->parameters();
    if (nm == smtlib::MINUS && ps.size() == 1) {
        if (!extract_const_rational(ps[0], out)) return false;
        out = out.negate();
        return true;
    }
    if (nm == smtlib::TO_REAL && ps.size() == 1) {
        return extract_const_rational(ps[0], out);
    }
    if (nm == smtlib::DIVIDE && ps.size() == 2) {
        Rational a, b;
        if (!extract_const_rational(ps[0], a) || !extract_const_rational(ps[1], b) || b.is_zero()) return false;
        out = a.div(b);
        return true;
    }
    return false;
}

bool is_uninterp_nullary_int(Term* t) {
    return t && t->is_application() && t->as_app()->num_params() == 0 &&
           !t->is_constant() && t->as_app()->function()->is_uninterpreted() &&
           !t->as_app()->function()->is_defined() && t->sort()->real_sort()->is_int_sort();
}

// Collect Int variables proven to take values strictly in {0, 1} by top-level hard constraints.
std::unordered_set<Term*, TermPtrHash, TermPtrEq> collect_zero_one_int_vars(
    const std::vector<Term*>& hard_terms) {
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> has_ge0, has_le1, out;
    auto scan = [&](auto&& self, Term* f) -> void {
        if (!f) return;
        while (f->is_annotated()) f = f->as_annot()->subterm();
        if (!f->is_application()) return;
        auto* app = f->as_app();
        std::string_view nm = app->function()->name();
        auto ps = app->parameters();
        if (nm == smtlib::AND) {
            for (Term* p : ps) self(self, p);
            return;
        }
        if (ps.size() == 2) {
            Rational c;
            if (nm == smtlib::GEQ) {
                if (is_uninterp_nullary_int(ps[0]) && extract_const_rational(ps[1], c) && c >= Rational::zero()) {
                    has_ge0.insert(ps[0]);
                } else if (is_uninterp_nullary_int(ps[1]) && extract_const_rational(ps[0], c) && c <= Rational::one()) {
                    has_le1.insert(ps[1]);
                }
            } else if (nm == smtlib::LEQ) {
                if (is_uninterp_nullary_int(ps[0]) && extract_const_rational(ps[1], c) && c <= Rational::one()) {
                    has_le1.insert(ps[0]);
                } else if (is_uninterp_nullary_int(ps[1]) && extract_const_rational(ps[0], c) && c >= Rational::zero()) {
                    has_ge0.insert(ps[1]);
                }
            } else if (nm == smtlib::OR) {
                // (or (= v 0) (= v 1))
                auto eq_val = [&](Term* e, Term*& v, Rational& r) -> bool {
                    while (e->is_annotated()) e = e->as_annot()->subterm();
                    if (!e->is_application() || e->as_app()->function()->name() != smtlib::EQUALS ||
                        e->as_app()->num_params() != 2) return false;
                    Term* a = e->as_app()->param(0);
                    Term* b = e->as_app()->param(1);
                    if (is_uninterp_nullary_int(a) && extract_const_rational(b, r)) { v = a; return true; }
                    if (is_uninterp_nullary_int(b) && extract_const_rational(a, r)) { v = b; return true; }
                    return false;
                };
                Term *v0 = nullptr, *v1 = nullptr;
                Rational r0, r1;
                if (eq_val(ps[0], v0, r0) && eq_val(ps[1], v1, r1) && v0 == v1 &&
                    ((r0.is_zero() && r1.is_one()) || (r0.is_one() && r1.is_zero()))) {
                    out.insert(v0);
                }
            }
        }
    };
    for (Term* hf : hard_terms) scan(scan, hf);
    for (Term* v : has_ge0) {
        if (has_le1.count(v)) out.insert(v);
    }
    return out;
}

bool try_extract_pb_sum(Theory& th,
                        Term* obj_term,
                        bool is_max,
                        const std::vector<Term*>& hard_terms,
                        std::vector<SoftConstraint>& out_softs,
                        Rational& out_offset,
                        bool& out_negate) {
    out_softs.clear();
    out_offset = Rational::zero();
    out_negate = false;
    if (!obj_term || !obj_term->sort()->real_sort()->is_numeric_sort()) return false;

    auto zo_vars = collect_zero_one_int_vars(hard_terms);
    std::vector<std::pair<Term*, Rational>> items;
    Rational const_offset = Rational::zero();

    std::function<bool(Term*, const Rational&)> walk = [&](Term* t, const Rational& scale) -> bool {
        if (!t) return false;
        while (t->is_annotated()) t = t->as_annot()->subterm();
        if (t->is_let()) t = formula_unlet(t);
        Rational cv;
        if (extract_const_rational(t, cv)) {
            const_offset = const_offset.add(scale.mul(cv));
            return true;
        }
        if (!t->is_application()) return false;
        auto* app = t->as_app();
        FunctionSymbol* fn = app->function();
        if (fn->is_defined() && fn->definition()) {
            return walk(expand_definitions(th, t), scale);
        }
        if (is_uninterp_nullary_int(t) && zo_vars.count(t)) {
            items.emplace_back(th.mk_eq(t, th.numeral(BigInt(1), th.int_sort())), scale);
            return true;
        }
        std::string_view nm = fn->name();
        auto ps = app->parameters();
        if (nm == smtlib::PLUS) {
            for (Term* p : ps) {
                if (!walk(p, scale)) return false;
            }
            return true;
        }
        if (nm == smtlib::MINUS) {
            if (ps.empty()) return false;
            if (ps.size() == 1) return walk(ps[0], scale.negate());
            if (!walk(ps[0], scale)) return false;
            Rational ns = scale.negate();
            for (size_t i = 1; i < ps.size(); ++i) {
                if (!walk(ps[i], ns)) return false;
            }
            return true;
        }
        if (nm == smtlib::TO_REAL && ps.size() == 1) {
            return walk(ps[0], scale);
        }
        if (nm == smtlib::MUL) {
            Rational coeff = Rational::one();
            Term* non_const = nullptr;
            for (Term* p : ps) {
                Rational pc;
                if (extract_const_rational(p, pc)) {
                    coeff = coeff.mul(pc);
                } else if (non_const != nullptr) {
                    return false;
                } else {
                    non_const = p;
                }
            }
            if (!non_const) {
                const_offset = const_offset.add(scale.mul(coeff));
                return true;
            }
            return walk(non_const, scale.mul(coeff));
        }
        if (nm == smtlib::DIVIDE && ps.size() >= 2) {
            Rational denom = Rational::one();
            for (size_t i = 1; i < ps.size(); ++i) {
                Rational dc;
                if (!extract_const_rational(ps[i], dc) || dc.is_zero()) return false;
                denom = denom.mul(dc);
            }
            return walk(ps[0], scale.div(denom));
        }
        if (nm == smtlib::ITE && ps.size() == 3) {
            Rational vt, ve;
            if (!extract_const_rational(ps[1], vt) || !extract_const_rational(ps[2], ve)) return false;
            const_offset = const_offset.add(scale.mul(ve));
            Rational diff = scale.mul(vt.sub(ve));
            if (!diff.is_zero()) items.emplace_back(ps[0], std::move(diff));
            return true;
        }
        return false;
    };

    if (!walk(obj_term, Rational::one()) || items.empty()) return false;

    out_offset = const_offset;
    out_negate = is_max;
    out_softs.reserve(items.size());
    if (!is_max) {
        // Minimize: offset + sum w_i * [c_i]
        for (const auto& [cond, w] : items) {
            if (w.is_zero()) continue;
            if (w.is_negative()) {
                out_offset = out_offset.add(w);
                out_softs.push_back({cond, w.negate()});
            } else {
                out_softs.push_back({th.mk_not(cond), w});
            }
        }
    } else {
        // Maximize: offset - penalty
        for (const auto& [cond, w] : items) {
            if (w.is_zero()) continue;
            if (w.is_negative()) {
                out_softs.push_back({th.mk_not(cond), w.negate()});
            } else {
                out_offset = out_offset.add(w);
                out_softs.push_back({cond, w});
            }
        }
    }
    return !out_softs.empty();
}

bool term_mentions(const Term* root, const Term* target) {
    if (!root || !target) return false;
    std::unordered_set<const Term*> vis;
    std::vector<const Term*> stk{root};
    while (!stk.empty()) {
        const Term* t = stk.back();
        stk.pop_back();
        if (!t || !vis.insert(t).second) continue;
        if (t == target) return true;
        if (t->is_annotated()) stk.push_back(t->as_annot()->subterm());
        else if (t->is_let()) {
            for (Term* v : t->as_let()->values()) stk.push_back(v);
            stk.push_back(t->as_let()->subterm());
        } else if (t->is_quantified()) {
            stk.push_back(t->as_quant()->subformula());
        } else if (t->is_lambda()) {
            stk.push_back(t->as_lambda()->subterm());
        } else if (t->is_match()) {
            stk.push_back(t->as_match()->data_term());
            for (const auto& c : t->as_match()->cases()) stk.push_back(c.body);
        } else if (t->is_application()) {
            const auto* app = t->as_app();
            const FunctionSymbol* fn = app->function();
            if (fn->is_defined() && fn->definition()) {
                stk.push_back(fn->definition());
            }
            for (Term* p : app->parameters()) stk.push_back(p);
        }
    }
    return false;
}

struct ZeroOneCardSum {
    int64_t const_base = 0;
    std::vector<Term*> lits;
    int64_t max_val() const noexcept { return const_base + static_cast<int64_t>(lits.size()); }
};

bool extract_zero_one_card_sum(Theory& th, Term* t, Term* forbidden_var, ZeroOneCardSum& out) {
    out.const_base = 0;
    out.lits.clear();
    if (!t || term_mentions(t, forbidden_var)) return false;

    auto parse_zo = [&](Term* e) -> bool {
        while (e->is_annotated()) e = e->as_annot()->subterm();
        Rational cv;
        if (extract_const_rational(e, cv)) {
            if (cv.is_zero()) return true;
            if (cv.is_one()) { ++out.const_base; return true; }
            return false;
        }
        if (!e->is_application() || e->as_app()->function()->name() != smtlib::ITE ||
            e->as_app()->num_params() != 3) return false;
        Rational vt, ve;
        if (!extract_const_rational(e->as_app()->param(1), vt) ||
            !extract_const_rational(e->as_app()->param(2), ve)) return false;
        if (!(vt.is_zero() || vt.is_one()) || !(ve.is_zero() || ve.is_one())) return false;
        if (vt.is_one() && ve.is_zero()) {
            out.lits.push_back(e->as_app()->param(0));
        } else if (vt.is_zero() && ve.is_one()) {
            out.lits.push_back(th.mk_not(e->as_app()->param(0)));
        } else if (vt.is_one() && ve.is_one()) {
            ++out.const_base;
        }
        return true;
    };

    while (t->is_annotated()) t = t->as_annot()->subterm();
    if (parse_zo(t)) return true;
    if (t->is_application() && t->as_app()->function()->name() == smtlib::PLUS) {
        for (Term* p : t->as_app()->parameters()) {
            if (!parse_zo(p)) return false;
        }
        return true;
    }
    return false;
}

Term* mk_at_least_term(Theory& th, const std::vector<Term*>& lits, int64_t need) {
    if (need <= 0) return th.true_term();
    if (need > static_cast<int64_t>(lits.size())) return th.false_term();
    if (need == 1) {
        return lits.size() == 1 ? lits[0] : th.mk_or(lits);
    }
    if (need == static_cast<int64_t>(lits.size())) {
        return lits.size() == 1 ? lits[0] : th.mk_and(lits);
    }
    std::string kstr = std::to_string(need);
    std::string_view idx[1] = {kstr};
    std::vector<Sort*> sorts(lits.size(), th.bool_sort());
    FunctionSymbol* f = th.get_function_with_result(smtlib::AT_LEAST, idx, th.bool_sort(), sorts);
    return th.term(f, lits);
}

Term* mk_at_most_term(Theory& th, const std::vector<Term*>& lits, int64_t cap) {
    if (cap < 0) return th.false_term();
    if (cap >= static_cast<int64_t>(lits.size())) return th.true_term();
    if (cap == 0) {
        std::vector<Term*> negs;
        negs.reserve(lits.size());
        for (Term* l : lits) negs.push_back(th.mk_not(l));
        return negs.size() == 1 ? negs[0] : th.mk_and(negs);
    }
    std::string kstr = std::to_string(cap);
    std::string_view idx[1] = {kstr};
    std::vector<Sort*> sorts(lits.size(), th.bool_sort());
    FunctionSymbol* f = th.get_function_with_result(smtlib::AT_MOST, idx, th.bool_sort(), sorts);
    return th.term(f, lits);
}

void patch_model_int_var(Theory& th, OptModelSnapshot& snap, FunctionSymbol* fn, const BigInt& val) {
    Term* vterm = th.numeral(val, th.int_sort());
    bool found = false;
    for (auto& [f, v] : snap.const_interps) {
        if (f == fn) { v = vterm; found = true; break; }
    }
    if (!found) snap.const_interps.emplace_back(fn, vterm);
    // Rebuild model_string cleanly, preserving func_interps and hiding internal aux symbols.
    std::ostringstream os;
    os << "(\n";
    for (const auto& [f, v] : snap.const_interps) {
        if (!f || f->is_intern() || f->name().rfind("@opt_", 0) == 0) continue;
        os << "  (define-fun " << print_term::quote_identifier(f->name()) << " () "
           << f->return_sort()->to_string() << " "
           << print_term::format_term(v, false) << ")\n";
    }
    for (const auto& fi : snap.func_interps) {
        if (!fi.fun || fi.fun->is_intern() || fi.fun->name().rfind("@opt_", 0) == 0) continue;
        os << "  (define-fun " << print_term::quote_identifier(fi.fun->name()) << " (";
        auto psorts = fi.fun->param_sorts();
        for (size_t i = 0; i < psorts.size(); ++i) {
            if (i > 0) os << " ";
            os << "(x!" << i << " " << psorts[i]->to_string() << ")";
        }
        os << ") " << fi.fun->return_sort()->to_string() << " ";
        for (size_t ei = 0; ei < fi.entries.size(); ++ei) {
            const auto& e = fi.entries[ei];
            os << "(ite ";
            if (e.args.size() == 1) {
                os << "(= x!0 " << print_term::format_term(e.args[0], false) << ")";
            } else {
                os << "(and";
                for (size_t ai = 0; ai < e.args.size(); ++ai) {
                    os << " (= x!" << ai << " " << print_term::format_term(e.args[ai], false) << ")";
                }
                os << ")";
            }
            os << " " << print_term::format_term(e.ret, false) << " ";
        }
        os << (fi.else_val ? print_term::format_term(fi.else_val, false) : "false");
        for (size_t ei = 0; ei < fi.entries.size(); ++ei) os << ")";
        os << ")\n";
    }
    os << ")";
    snap.model_string = os.str();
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
    return snap;
}

// Rewrites `min x` s.t. `x >= S_j` (or `max x` s.t. `x <= S_j`), where each `S_j`
// is a 0-1 cardinality sum and `x` occurs nowhere else, into a PB/MaxSAT problem
// over threshold indicators `p_1 .. p_T`.
bool try_solve_minmax_of_sums(HelixSolver& w,
                              Term* wobj,
                              bool is_max,
                              std::string_view maxsat_engine,
                              const MaxSmtConfig& ms_cfg,
                              bool commit_optimal,
                              OptSmtResult& out_res) {
    if (!is_uninterp_nullary_int(wobj)) return false;
    Theory& th = w.theory();

    std::vector<Term*> flat;
    std::function<void(Term*)> flatten = [&](Term* f) {
        if (!f) return;
        while (f->is_annotated()) f = f->as_annot()->subterm();
        if (f->is_application() && f->as_app()->function()->name() == smtlib::AND) {
            for (Term* p : f->as_app()->parameters()) flatten(p);
            return;
        }
        flat.push_back(f);
    };
    for (Term* a : w.get_assertions()) flatten(a);

    std::vector<Term*> other_hard;
    std::vector<ZeroOneCardSum> card_bounds;
    bool has_lb = false, has_ub = false;
    int64_t min_lb = 0, max_ub = 0;

    auto extract_int64 = [](Term* t, int64_t& out) -> bool {
        Rational r;
        if (!extract_const_rational(t, r) || !r.is_integral()) return false;
        const BigInt& n = r.numerator();
        if (n < BigInt(std::numeric_limits<int64_t>::min() / 4) ||
            n > BigInt(std::numeric_limits<int64_t>::max() / 4)) return false;
        out = std::stoll(n.to_string());
        return true;
    };

    for (Term* c : flat) {
        if (!term_mentions(c, wobj)) {
            other_hard.push_back(c);
            continue;
        }
        while (c->is_annotated()) c = c->as_annot()->subterm();
        if (!c->is_application() || c->as_app()->num_params() != 2) return false;
        std::string_view nm = c->as_app()->function()->name();
        Term* lhs = c->as_app()->param(0);
        Term* rhs = c->as_app()->param(1);

        // Normalize into `wobj >= expr + delta` (is_ge = true) or `wobj <= expr + delta` (is_ge = false).
        bool is_ge = false;
        Term* other = nullptr;
        int64_t delta = 0;
        if (lhs == wobj) {
            other = rhs;
            if (nm == smtlib::GEQ) { is_ge = true; delta = 0; }
            else if (nm == smtlib::GT) { is_ge = true; delta = 1; }
            else if (nm == smtlib::LEQ) { is_ge = false; delta = 0; }
            else if (nm == smtlib::LT) { is_ge = false; delta = -1; }
            else return false;
        } else if (rhs == wobj) {
            other = lhs;
            if (nm == smtlib::LEQ) { is_ge = true; delta = 0; }
            else if (nm == smtlib::LT) { is_ge = true; delta = 1; }
            else if (nm == smtlib::GEQ) { is_ge = false; delta = 0; }
            else if (nm == smtlib::GT) { is_ge = false; delta = -1; }
            else return false;
        } else {
            return false;
        }

        int64_t kv = 0;
        if (extract_int64(other, kv)) {
            kv += delta;
            if (is_ge) {
                min_lb = has_lb ? std::max(min_lb, kv) : kv;
                has_lb = true;
            } else {
                max_ub = has_ub ? std::min(max_ub, kv) : kv;
                has_ub = true;
            }
            continue;
        }

        if ((!is_max && !is_ge) || (is_max && is_ge)) return false;
        ZeroOneCardSum cs;
        if (!extract_zero_one_card_sum(th, other, wobj, cs)) return false;
        cs.const_base += delta;
        card_bounds.push_back(std::move(cs));
    }

    if (card_bounds.empty()) return false;

    int64_t lo = 0, hi = 0;
    if (!is_max) {
        lo = card_bounds[0].const_base;
        hi = card_bounds[0].max_val();
        for (const auto& cb : card_bounds) {
            lo = std::max(lo, cb.const_base);
            hi = std::max(hi, cb.max_val());
        }
        if (has_lb) {
            lo = std::max(lo, min_lb);
            hi = std::max(hi, lo);
        }
        if (has_ub) {
            if (lo > max_ub) {
                out_res.status = LBool::UNSAT;
                return true;
            }
            hi = std::min(hi, max_ub);
        }
    } else {
        hi = card_bounds[0].max_val();
        lo = card_bounds[0].const_base;
        for (const auto& cb : card_bounds) {
            hi = std::min(hi, cb.max_val());
            lo = std::min(lo, cb.const_base);
        }
        if (has_ub) {
            hi = std::min(hi, max_ub);
            lo = std::min(lo, hi);
        }
        if (has_lb) {
            if (min_lb > hi) {
                out_res.status = LBool::UNSAT;
                return true;
            }
            lo = std::max(lo, min_lb);
        }
    }

    const int64_t T = hi - lo;
    if (T < 0 || T > 256) return false;

    static std::atomic<uint64_t> mm_counter{0};
    const uint64_t tag = mm_counter.fetch_add(1, std::memory_order_relaxed);
    std::vector<Term*> pvars;
    pvars.reserve(static_cast<size_t>(T));
    for (int64_t t = 1; t <= T; ++t) {
        std::string nm = "@opt_mm_" + std::to_string(tag) + "_" + std::to_string(t);
        FunctionSymbol* pf = th.get_or_create_fresh_aux_fun(nm, {}, th.bool_sort());
        pvars.push_back(th.term(pf));
    }

    std::vector<Term*> link_hard;
    if (!is_max && has_ub) {
        for (const auto& cb : card_bounds) {
            link_hard.push_back(mk_at_most_term(th, cb.lits, max_ub - cb.const_base));
        }
    } else if (is_max && has_lb) {
        for (const auto& cb : card_bounds) {
            link_hard.push_back(mk_at_least_term(th, cb.lits, min_lb - cb.const_base));
        }
    }
    for (int64_t t = 1; t < T; ++t) {
        link_hard.push_back(th.mk_or(th.mk_not(pvars[static_cast<size_t>(t)]),
                                     pvars[static_cast<size_t>(t - 1)]));
    }
    for (const auto& cb : card_bounds) {
        for (int64_t t = 1; t <= T; ++t) {
            Term* pt = pvars[static_cast<size_t>(t - 1)];
            int64_t need = (lo + t) - cb.const_base;
            if (!is_max) {
                if (need <= 0) {
                    link_hard.push_back(pt);
                } else if (need <= static_cast<int64_t>(cb.lits.size())) {
                    link_hard.push_back(th.mk_or(pt, mk_at_most_term(th, cb.lits, need - 1)));
                }
            } else {
                if (need > static_cast<int64_t>(cb.lits.size())) {
                    link_hard.push_back(th.mk_not(pt));
                } else if (need > 0) {
                    link_hard.push_back(th.mk_or(th.mk_not(pt), mk_at_least_term(th, cb.lits, need)));
                }
            }
        }
    }

    std::vector<SoftConstraint> softs;
    softs.reserve(static_cast<size_t>(T));
    for (int64_t t = 1; t <= T; ++t) {
        Term* pt = pvars[static_cast<size_t>(t - 1)];
        softs.push_back({is_max ? pt : th.mk_not(pt), Rational::one()});
    }

    std::vector<Term*> rew_hard = other_hard;
    rew_hard.insert(rew_hard.end(), link_hard.begin(), link_hard.end());

    MaxSmtConfig local_cfg = ms_cfg;
    local_cfg.on_model = nullptr;
    local_cfg.drain_extra_hard = nullptr;

    MaxSmtResult mr;
    if (local_cfg.enable_sat && is_pure_propositional_problem(rew_hard, softs)) {
        bool fallback = false;
        std::vector<Term*> extra;
        mr = solve_sat_maxsmt(th, rew_hard, softs, maxsat_engine, local_cfg, fallback, extra);
        if (fallback) return false;
    } else {
        w.push(1);
        for (Term* lf : link_hard) w.assert_term(lf);
        mr = solve_maxsmt(w, softs, maxsat_engine, false, nullptr, local_cfg);
        w.pop(1);
    }

    out_res.status = mr.status;
    out_res.reason_unknown = mr.reason_unknown;
    if (mr.status == LBool::UNSAT) return true;

    if (!is_max) {
        out_res.lower = mr.lower.add_rational(Rational::value_of(BigInt(lo)));
        out_res.upper = mr.upper.add_rational(Rational::value_of(BigInt(lo)));
    } else {
        out_res.lower = mr.upper.negate().add_rational(Rational::value_of(BigInt(hi)));
        out_res.upper = mr.lower.negate().add_rational(Rational::value_of(BigInt(hi)));
    }

    if (mr.status == LBool::SAT || !mr.const_model.empty()) {
        OptModelSnapshot snap = snapshot_from_maxsmt_res(mr);
        if (mr.upper.is_finite()) {
            BigInt xv = !is_max
                ? (BigInt(lo) + mr.upper.finite.numerator())
                : (BigInt(hi) - mr.upper.finite.numerator());
            patch_model_int_var(th, snap, wobj->as_app()->function(), xv);
        }
        out_res.have_model = snap.available;
        out_res.const_model = std::move(snap.const_interps);
        out_res.model_string = std::move(snap.model_string);
        out_res.func_interps = std::move(snap.func_interps);
        out_res.sort_universes = std::move(snap.sort_universes);
        out_res.div_zero_interps = std::move(snap.div_zero_interps);
        out_res.fp_partial_interps = std::move(snap.fp_partial_interps);
    }

    if (commit_optimal && mr.status == LBool::SAT &&
        out_res.lower == out_res.upper && out_res.lower.is_finite()) {
        w.assert_term(th.mk_eq(wobj, th.numeral(out_res.lower.finite.numerator(), th.int_sort())));
    }
    return true;
}

} // namespace

struct OptContext::WorkerState {
    struct ScopeMark {
        size_t hard_count = 0;
        size_t tracked_count = 0;
        size_t init_count = 0;
    };

    std::unique_ptr<HelixSolver> solver;
    OptTranslator tr;
    OptTranslator tr_back;

    // Configuration fingerprint.
    bool pure_linear_mode = false;
    bool has_maxsmt = false;
    bool elim_quantifiers = true;
    std::string logic;
    Logics effective_logic = Logics::all_logic();
    int64_t timeout_ms = 0;
    int64_t rlimit = 0;
    int64_t random_seed = 0;
    std::string sat_solver = "auto";
    std::string sat_profile = "default";
    std::string mcsat_mode = "auto";
    bool mcsat_na_mgcd = false;
    bool mcsat_na_nlsat = false;
    bool mcsat_na_bound = false;
    int64_t mcsat_na_bound_min = -1;
    int64_t mcsat_na_bound_max = -1;
    bool mcsat_l2o = false;
    bool mcsat_partial_restart = true;
    bool core_minimize = false;

    // Incremental sync state (lockstep with OptContext's push/pop stack).
    size_t synced_hard_count = 0;
    size_t synced_tracked_count = 0;
    size_t synced_init_count = 0;
    std::vector<ScopeMark> marks;

    // Persistent Pareto scope (kept open across successive check() calls for clause reuse).
    bool pareto_blocks_active = false;
    size_t pareto_blocked_count = 0;
    uint64_t pareto_epoch = 0;
    std::vector<Term*> pareto_assumps;

    WorkerState(Theory& src_th, std::unique_ptr<HelixSolver> s)
        : solver(std::move(s)),
          tr(src_th, solver->theory()),
          tr_back(solver->theory(), src_th) {}

    void push_temp() {
        tr.push();
        tr_back.push();
        solver->push(1);
    }

    void pop_temp() {
        solver->pop(1);
        tr.pop();
        tr_back.pop();
    }

    void push_scope() {
        marks.push_back({synced_hard_count, synced_tracked_count, synced_init_count});
        push_temp();
    }

    void pop_scope() {
        const ScopeMark mk = marks.back();
        marks.pop_back();
        pop_temp();
        synced_hard_count = mk.hard_count;
        synced_tracked_count = mk.tracked_count;
        synced_init_count = mk.init_count;
    }

    bool matches_config(bool lin, bool maxsmt, const OptParams& p,
                        const Logics& eff_logic, size_t cur_init_size) const {
        return pure_linear_mode == lin &&
               has_maxsmt == maxsmt &&
               elim_quantifiers == p.elim_quantifiers &&
               logic == p.logic &&
               logic_subsumes(effective_logic, eff_logic) &&
               timeout_ms == p.timeout_ms &&
               rlimit == p.rlimit &&
               random_seed == p.random_seed &&
               sat_solver == p.sat_solver &&
               sat_profile == p.sat_profile &&
               mcsat_mode == p.mcsat_mode &&
               mcsat_na_mgcd == p.mcsat_na_mgcd &&
               mcsat_na_nlsat == p.mcsat_na_nlsat &&
               mcsat_na_bound == p.mcsat_na_bound &&
               mcsat_na_bound_min == p.mcsat_na_bound_min &&
               mcsat_na_bound_max == p.mcsat_na_bound_max &&
               mcsat_l2o == p.mcsat_l2o &&
               mcsat_partial_restart == p.mcsat_partial_restart &&
               core_minimize == p.core_minimize &&
               cur_init_size >= synced_init_count;
    }

    void sync_slice(OptContext& ctx,
                    size_t tracked_end,
                    size_t hard_end,
                    size_t init_end,
                    bool clone_decls = true) {
        if (clone_decls) {
            (void)tr.clone_declarations();
        }
        while (synced_tracked_count < tracked_end) {
            const auto& [tf, tl] = ctx.tracked_[synced_tracked_count++];
            Term* wtf = apply_lra_qe_if_needed(solver->theory(), tr.translate_term(tf), elim_quantifiers);
            Term* wtl = tr.translate_term(tl);
            solver->assert_term(solver->theory().mk_implies(wtl, wtf));
        }
        while (synced_hard_count < hard_end) {
            const size_t idx = synced_hard_count++;
            if (idx < ctx.hard_is_tracked_.size() && ctx.hard_is_tracked_[idx]) continue;
            Term* hf = ctx.hard_[idx];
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
    worker_->pop_temp();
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
    pareto1_done_ = false;
    pareto_points_.clear();
    pareto_assumps_.clear();
    ++pareto_epoch_;
}

void OptContext::reset_box() {
    box_active_ = false;
    box_index_ = 0;
    box_models_.clear();
    box_statuses_.clear();
    box_assumps_.clear();
}

void OptContext::reset_objective_bounds() {
    for (auto& obj : objectives_) {
        if (obj.kind == ObjKind::MaxSmt) {
            obj.lower = OptValue::zero();
            obj.upper = OptValue::zero();
        } else {
            obj.lower = OptValue::neg_inf();
            obj.upper = OptValue::pos_inf();
        }
    }
}

void OptContext::set_on_model(OptOnModelCallback cb) {
    on_model_cb_ = std::move(cb);
}

const OptModelSnapshot& OptContext::get_box_model(unsigned idx) const {
    if (idx >= objectives_.size()) {
        throw SMTLIBException("Box model index out of bounds");
    }
    if (idx < box_models_.size() && box_models_[idx].available) {
        return box_models_[idx];
    }
    return model_;
}

void OptContext::push() {
    hard_marks_.push_back(hard_.size());
    tracked_marks_.push_back(tracked_.size());
    init_marks_.push_back(init_vals_.size());
    obj_marks_.push_back(objectives_.size());
    soft_trail_marks_.push_back(soft_term_trail_.size());
    hard_cache_marks_.push_back(hard_cache_);
    reset_pareto();
    reset_box();
    if (worker_) {
        if (worker_->marks.size() + 1 != hard_marks_.size()) {
            reset_worker();
        } else {
            // Flush any pending level-k assertions/declarations before pushing level k+1
            // so they remain anchored in level k.
            worker_->sync_slice(*this, tracked_.size(), hard_.size(), init_vals_.size(), /*clone_decls=*/true);
            worker_->push_scope();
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
        hard_is_tracked_.resize(hard_marks_.back());
        hard_marks_.pop_back();
        tracked_.resize(tracked_marks_.back());
        tracked_marks_.pop_back();
        init_vals_.resize(init_marks_.back());
        init_marks_.pop_back();
        if (!hard_cache_marks_.empty()) {
            hard_cache_ = hard_cache_marks_.back();
            hard_cache_marks_.pop_back();
        } else {
            hard_cache_ = {};
        }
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
            if (worker_->marks.empty()) {
                reset_worker();
            } else {
                worker_->pop_scope();
            }
        }
    }
    model_.available = false;
    unsat_core_.clear();
    last_result_ = LBool::UNKNOWN;
    reset_pareto();
    reset_box();
}

void OptContext::add_hard(Term* f) {
    if (!f || !f->sort()->is_bool_sort()) {
        throw SMTLIBException("Hard constraint must have sort Bool");
    }
    if (calling_on_model_) {
        for (size_t i = 0; i < hard_.size(); ++i) {
            if (hard_[i] == f && (i >= hard_is_tracked_.size() || !hard_is_tracked_[i])) return;
        }
        hard_.push_back(f);
        hard_is_tracked_.push_back(0);
        callback_extra_hard_.push_back(f);
        return;
    }
    hard_.push_back(f);
    hard_is_tracked_.push_back(0);
    reset_pareto();
    reset_box();
}

void OptContext::add_hard_tracked(Term* f, Term* track_lit) {
    if (!f || !f->sort()->is_bool_sort() || !track_lit || !track_lit->sort()->is_bool_sort()) {
        throw SMTLIBException("Tracked constraint and label must have sort Bool");
    }
    hard_.push_back(f);
    hard_is_tracked_.push_back(1);
    tracked_.emplace_back(f, track_lit);
    reset_pareto();
    reset_box();
}

unsigned OptContext::add_soft(Term* f, const Rational& weight, std::string_view id) {
    if (!f || !f->sort()->is_bool_sort()) {
        throw SMTLIBException("Soft constraint must have sort Bool");
    }
    if (!weight.is_rational() || weight.is_negative()) {
        throw SMTLIBException("Soft constraint weight must be finite and non-negative");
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
    reset_box();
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
    reset_box();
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
    Sort* fallback_sort = nullptr;
    if (o.kind != ObjKind::MaxSmt && o.term) {
        fallback_sort = o.term->sort();
        if (fallback_sort->real_sort()->is_real_sort()) prefer_int = false;
    }
    return o.lower.to_term(th_, prefer_int, fallback_sort);
}

Term* OptContext::get_upper_term(unsigned idx) const {
    const auto& o = objective(idx);
    bool prefer_int = true;
    Sort* fallback_sort = nullptr;
    if (o.kind != ObjKind::MaxSmt && o.term) {
        fallback_sort = o.term->sort();
        if (fallback_sort->real_sort()->is_real_sort()) prefer_int = false;
    }
    return o.upper.to_term(th_, prefer_int, fallback_sort);
}

std::vector<Term*> OptContext::get_lower_vector(unsigned idx) const {
    return objective(idx).lower.to_vector_terms(th_);
}

std::vector<Term*> OptContext::get_upper_vector(unsigned idx) const {
    return objective(idx).upper.to_vector_terms(th_);
}

void OptContext::refresh_hard_feature_cache() const {
    if (hard_cache_.scanned_hard > hard_.size() || hard_cache_.scanned_tracked > tracked_.size()) {
        hard_cache_ = {};
    }
    if (hard_cache_.scanned_hard < hard_.size()) {
        std::span<Term* const> new_hard(hard_.data() + hard_cache_.scanned_hard,
                                        hard_.size() - hard_cache_.scanned_hard);
        hard_cache_.features.merge(scan_formula_features(new_hard));
        for (Term* hf : new_hard) {
            if (!hard_cache_.has_quant && contains_quantifier(hf)) {
                hard_cache_.has_quant = true;
            }
            if (hard_cache_.all_linear && !is_pure_linear_term(hf)) {
                hard_cache_.all_linear = false;
            }
        }
        hard_cache_.scanned_hard = hard_.size();
    }
    if (hard_cache_.scanned_tracked < tracked_.size()) {
        std::vector<Term*> new_tracked;
        new_tracked.reserve((tracked_.size() - hard_cache_.scanned_tracked) * 2);
        for (size_t i = hard_cache_.scanned_tracked; i < tracked_.size(); ++i) {
            if (tracked_[i].first) new_tracked.push_back(tracked_[i].first);
            if (tracked_[i].second) new_tracked.push_back(tracked_[i].second);
        }
        hard_cache_.features.merge(scan_formula_features(new_tracked));
        hard_cache_.scanned_tracked = tracked_.size();
    }
}

OptContext::WorkerState& OptContext::ensure_worker(bool pure_linear_mode,
                                                   bool has_maxsmt,
                                                   const std::vector<Term*>& assumptions) {
    // Derive effective worker logic via incremental FormulaFeatures when no explicit logic was set.
    Logics eff_logic = Logics::all_logic();
    bool use_named_set_logic = false;
    if (!params_.logic.empty() && !has_maxsmt) {
        use_named_set_logic = true;
        eff_logic = Logics::value_of(params_.logic);
    } else if (!has_maxsmt && !on_model_cb_ &&
               (!hard_.empty() || !tracked_.empty() || !objectives_.empty() || !assumptions.empty())) {
        refresh_hard_feature_cache();
        FormulaFeatures ff = hard_cache_.features;
        std::vector<Term*> extra_terms;
        extra_terms.reserve(objectives_.size() + assumptions.size());
        for (const auto& o : objectives_) {
            if (o.kind != ObjKind::MaxSmt && o.term) extra_terms.push_back(o.term);
        }
        for (Term* a : assumptions) {
            if (a) extra_terms.push_back(a);
        }
        if (!extra_terms.empty()) {
            ff.merge(scan_formula_features(extra_terms));
        }
        if (ff.has_int && ff.has_real) ff.has_int_real_mix = true;
        eff_logic = ff.resolve_effective_logic(th_.has_logic() ? &th_.logic() : nullptr);
    }

    if (worker_ &&
        worker_->matches_config(pure_linear_mode, has_maxsmt, params_, eff_logic, init_vals_.size()) &&
        worker_->marks.size() == hard_marks_.size() &&
        worker_->synced_hard_count <= hard_.size() &&
        worker_->synced_tracked_count <= tracked_.size()) {
        ++stats_.worker_reuses;
        const bool needs_sync =
            worker_->synced_hard_count < hard_.size() ||
            worker_->synced_tracked_count < tracked_.size() ||
            worker_->synced_init_count < init_vals_.size();
        // Never assert new base-level constraints while the temporary Pareto sub-scope is open.
        if (needs_sync && worker_->pareto_blocks_active) {
            unwind_worker_pareto();
        }
        if (!worker_->pareto_blocks_active) {
            worker_->sync_slice(*this, tracked_.size(), hard_.size(), init_vals_.size(), /*clone_decls=*/true);
        }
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
    s->theory().set_global_declarations(th_.global_declarations());
    if (params_.timeout_ms > 0) s->set_option(":timeout", params_.timeout_ms);
    if (params_.rlimit > 0) s->set_option(":reproducible-resource-limit", params_.rlimit);
    if (params_.random_seed != 0) s->set_option(":random-seed", params_.random_seed);
    s->set_option(":sat-solver", params_.sat_solver);
    s->set_option(":sat-profile", params_.sat_profile);
    s->set_option(":mcsat", params_.mcsat_mode);
    s->set_option(":mcsat-na-mgcd", params_.mcsat_na_mgcd);
    s->set_option(":mcsat-na-nlsat", params_.mcsat_na_nlsat);
    s->set_option(":mcsat-na-bound", params_.mcsat_na_bound);
    s->set_option(":mcsat-na-bound-min", params_.mcsat_na_bound_min);
    s->set_option(":mcsat-na-bound-max", params_.mcsat_na_bound_max);
    s->set_option(":mcsat-l2o", params_.mcsat_l2o);
    s->set_option(":mcsat-partial-restart", params_.mcsat_partial_restart);
    s->set_option(smtlib::CORE_MINIMIZE, params_.core_minimize);
    if (pure_linear_mode) {
        s->set_option(":diff-logic-fast", false);
        s->set_option(":core-preproc", false);
    }
    if (use_named_set_logic) {
        s->set_logic(params_.logic);
    } else {
        s->theory().set_logic(eff_logic);
    }

    worker_ = std::make_unique<WorkerState>(th_, std::move(s));
    worker_->pure_linear_mode = pure_linear_mode;
    worker_->has_maxsmt = has_maxsmt;
    worker_->elim_quantifiers = params_.elim_quantifiers;
    worker_->logic = params_.logic;
    worker_->effective_logic = eff_logic;
    worker_->timeout_ms = params_.timeout_ms;
    worker_->rlimit = params_.rlimit;
    worker_->random_seed = params_.random_seed;
    worker_->sat_solver = params_.sat_solver;
    worker_->sat_profile = params_.sat_profile;
    worker_->mcsat_mode = params_.mcsat_mode;
    worker_->mcsat_na_mgcd = params_.mcsat_na_mgcd;
    worker_->mcsat_na_nlsat = params_.mcsat_na_nlsat;
    worker_->mcsat_na_bound = params_.mcsat_na_bound;
    worker_->mcsat_na_bound_min = params_.mcsat_na_bound_min;
    worker_->mcsat_na_bound_max = params_.mcsat_na_bound_max;
    worker_->mcsat_l2o = params_.mcsat_l2o;
    worker_->mcsat_partial_restart = params_.mcsat_partial_restart;
    worker_->core_minimize = params_.core_minimize;
    ++stats_.worker_builds;

    // Mirror existing push/pop scopes so future pop() stays in lockstep.
    // Only clone all user declarations at the leaf scope so inner-scope declarations
    // never leak into outer scopes of the worker Theory.
    const size_t n_scopes = hard_marks_.size();
    for (size_t lvl = 0; lvl <= n_scopes; ++lvl) {
        size_t h_end = (lvl < n_scopes) ? hard_marks_[lvl] : hard_.size();
        size_t t_end = (lvl < n_scopes) ? tracked_marks_[lvl] : tracked_.size();
        size_t i_end = (lvl < n_scopes) ? init_marks_[lvl] : init_vals_.size();
        worker_->sync_slice(*this, t_end, h_end, i_end, /*clone_decls=*/(lvl == n_scopes));
        if (lvl < n_scopes) {
            worker_->push_scope();
        }
    }
    return *worker_;
}

OptModelSnapshot OptContext::translate_model_from(
    HelixSolver& worker,
    const std::vector<std::pair<FunctionSymbol*, Term*>>& wconsts,
    const std::string& wmodel_str,
    const std::vector<ModelBuilder::FuncInterpData>& wfis,
    const std::vector<std::pair<Sort*, std::vector<Term*>>>& wunivs,
    const std::vector<ModelBuilder::DivZeroEntry>& wdz,
    const std::vector<ModelBuilder::FpPartialEntry>& wfp) {
    OptTranslator tr(worker.theory(), th_);
    OptModelSnapshot out;
    out.available = true;
    out.model_string = wmodel_str;
    out.const_interps.reserve(wconsts.size());
    for (const auto& [fn, val] : wconsts) {
        if (!fn || fn->is_intern() || fn->name().rfind("@opt_", 0) == 0) continue;
        out.const_interps.emplace_back(tr.translate_fun(fn), tr.translate_term(val));
    }
    out.func_interps.reserve(wfis.size());
    for (const auto& rf : wfis) {
        if (!rf.fun || rf.fun->is_intern() || rf.fun->name().rfind("@opt_", 0) == 0) continue;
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
        out.func_interps.push_back(std::move(nf));
    }
    out.sort_universes.reserve(wunivs.size());
    for (const auto& [s, u] : wunivs) {
        Sort* ts = tr.translate_sort(s);
        std::vector<Term*> tu;
        tu.reserve(u.size());
        for (Term* t : u) tu.push_back(tr.translate_term(t));
        out.sort_universes.emplace_back(ts, std::move(tu));
    }
    out.div_zero_interps.reserve(wdz.size());
    for (const auto& e : wdz) {
        Term* tv = e.value ? tr.translate_term(e.value) : nullptr;
        if (tv) out.div_zero_interps.push_back({e.op, e.dividend, tv});
    }
    out.fp_partial_interps = wfp;
    return out;
}

OptModelSnapshot OptContext::translate_model_snapshot(HelixSolver& worker, const OptModelSnapshot& wsnap) {
    if (!wsnap.available) return OptModelSnapshot{};
    return translate_model_from(worker,
                                wsnap.const_interps, wsnap.model_string,
                                wsnap.func_interps, wsnap.sort_universes,
                                wsnap.div_zero_interps, wsnap.fp_partial_interps);
}

void OptContext::copy_model_from(HelixSolver& worker,
                                 const std::vector<std::pair<FunctionSymbol*, Term*>>& wconsts,
                                 const std::string& wmodel_str,
                                 const std::vector<ModelBuilder::FuncInterpData>& wfis,
                                 const std::vector<std::pair<Sort*, std::vector<Term*>>>& wunivs,
                                 const std::vector<ModelBuilder::DivZeroEntry>& wdz,
                                 const std::vector<ModelBuilder::FpPartialEntry>& wfp) {
    model_ = translate_model_from(worker, wconsts, wmodel_str, wfis, wunivs, wdz, wfp);
}

void OptContext::emit_model_hooks(const OptModelSnapshot& snap) {
    if (!snap.available) return;
    if (params_.dump_models && !snap.model_string.empty()) {
        std::cout << snap.model_string << "\n" << std::flush;
    }
    if (!params_.solution_prefix.empty() && !snap.model_string.empty()) {
        std::string fname = params_.solution_prefix + std::to_string(model_dump_counter_++) + ".smt2";
        std::ofstream ofs(fname);
        if (ofs) {
            ofs << snap.model_string << "\n";
        }
    }
    if (on_model_cb_) {
        auto cb = on_model_cb_;
        struct Guard {
            bool& flag;
            explicit Guard(bool& f) : flag(f) { flag = true; }
            ~Guard() { flag = false; }
        } g(calling_on_model_);
        cb(snap);
    }
}

MaxSmtConfig OptContext::make_maxsmt_cfg(WorkerState& ws, bool enable_hooks) {
    MaxSmtConfig cfg;
    cfg.maxlex_enable = params_.maxlex_enable;
    cfg.enable_core_rotate = params_.enable_core_rotate;
    cfg.lp_relaxation = params_.maxres_lp_relaxation;
    cfg.lp_relaxation_rlimit = params_.lp_relaxation_rlimit;
    cfg.elim_01 = params_.elim_01;
    cfg.enable_sat = params_.enable_sat;
    cfg.enable_lns = params_.enable_lns;
    cfg.lns_conflicts = params_.lns_conflicts;
    cfg.enable_sls = params_.enable_sls;
    cfg.incremental = params_.incremental;
    cfg.sat_solver = params_.sat_solver;
    cfg.sat_profile = params_.sat_profile;
    cfg.timeout_ms = params_.timeout_ms;
    cfg.rlimit = params_.rlimit;
    cfg.random_seed = params_.random_seed;
    if (enable_hooks && (on_model_cb_ || params_.dump_models || !params_.solution_prefix.empty())) {
        cfg.on_model = [this, &ws](const OptModelSnapshot& wsnap) {
            OptModelSnapshot ts = translate_model_snapshot(*ws.solver, wsnap);
            emit_model_hooks(ts);
        };
        cfg.drain_extra_hard = [this, &ws]() {
            std::vector<Term*> out;
            if (callback_extra_hard_.empty()) return out;
            (void)ws.tr.clone_declarations();
            out.reserve(callback_extra_hard_.size());
            for (Term* f : callback_extra_hard_) {
                out.push_back(apply_lra_qe_if_needed(ws.solver->theory(),
                                                     ws.tr.translate_term(f),
                                                     ws.elim_quantifiers));
            }
            callback_extra_hard_.clear();
            return out;
        };
    }
    return cfg;
}

OptSmtConfig OptContext::make_optsmt_cfg(WorkerState& ws, bool enable_hooks) {
    OptSmtConfig cfg;
    cfg.bisect_rounds = params_.bisect_rounds;
    cfg.timeout_ms = params_.timeout_ms;
    cfg.engine = params_.optsmt_engine;
    if (enable_hooks && (on_model_cb_ || params_.dump_models || !params_.solution_prefix.empty())) {
        cfg.on_model = [this, &ws](const OptModelSnapshot& wsnap) {
            OptModelSnapshot ts = translate_model_snapshot(*ws.solver, wsnap);
            emit_model_hooks(ts);
        };
        cfg.drain_extra_hard = [this, &ws]() {
            std::vector<Term*> out;
            if (callback_extra_hard_.empty()) return out;
            (void)ws.tr.clone_declarations();
            out.reserve(callback_extra_hard_.size());
            for (Term* f : callback_extra_hard_) {
                out.push_back(apply_lra_qe_if_needed(ws.solver->theory(),
                                                     ws.tr.translate_term(f),
                                                     ws.elim_quantifiers));
            }
            callback_extra_hard_.clear();
            return out;
        };
    }
    return cfg;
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
    callback_extra_hard_.clear();

    if (params_.dump_benchmarks) {
        std::string fname = "opt_benchmark_" + std::to_string(bench_dump_counter_++) + ".smt2";
        std::ofstream ofs(fname);
        if (ofs) ofs << to_string();
    }

    // Box cross-check iteration:
    // subsequent optimize() calls yield box_models_[1..n-1] and then UNSAT.
    const bool reusing_box = (params_.priority == "box" &&
                              box_active_ &&
                              box_assumps_ == assumptions &&
                              !objectives_.empty());
    if (reusing_box) {
        if (box_index_ < box_models_.size()) {
            model_ = box_models_[box_index_];
            LBool st = (box_index_ < box_statuses_.size()) ? box_statuses_[box_index_] : LBool::SAT;
            if (!model_.available && st == LBool::SAT) st = LBool::UNKNOWN;
            ++box_index_;
            last_result_ = st;
            stats_.last_time_sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
            return st;
        }
        box_active_ = false;
        box_index_ = 0;
        model_.available = false;
        last_result_ = LBool::UNSAT;
        stats_.last_time_sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        return LBool::UNSAT;
    }
    reset_box();

    // Reset Pareto state whenever priority leaves pareto or per-call assumptions change
    // so previous Pareto blocking clauses never leak across distinct assumption sets.
    if (pareto_active_ && (params_.priority != "pareto" || pareto_assumps_ != assumptions)) {
        reset_pareto();
    }
    // Single-objective Pareto (matching Z3): call 1 solves via lex, call 2 returns UNSAT.
    if (params_.priority == "pareto" && objectives_.size() == 1 && pareto1_done_) {
        pareto1_done_ = false;
        pareto_active_ = false;
        pareto_assumps_.clear();
        reset_objective_bounds();
        model_.available = false;
        last_result_ = LBool::UNSAT;
        stats_.last_time_sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        return LBool::UNSAT;
    }

    // Reset objective bounds for every fresh check (and before Pareto next-point search)
    // so an UNSAT or partial UNKNOWN result never leaves stale bounds from an earlier SAT check.
    reset_objective_bounds();

    // Build effective hard / assumption lists in `th_` for direct SAT fast-paths
    // (avoiding WorkerState/DPLLEngine completely for pure propositional WCNF/OPB/MaxSAT).
    const bool need_assumps = !assumptions.empty() || !tracked_.empty();
    auto build_eff_hard_assumps = [&](std::vector<Term*>& eff_hard,
                                      std::vector<Term*>& eff_assumps) {
        for (const auto& [tf, tl] : tracked_) {
            eff_hard.push_back(th_.mk_implies(tl, tf));
            eff_assumps.push_back(tl);
        }
        for (size_t i = 0; i < hard_.size(); ++i) {
            if (i < hard_is_tracked_.size() && hard_is_tracked_[i]) continue;
            eff_hard.push_back(hard_[i]);
        }
        for (Term* a : assumptions) eff_assumps.push_back(a);
    };

    if (params_.enable_sat && !params_.incremental && params_.priority != "pareto") {
        std::vector<Term*> eff_hard;
        std::vector<Term*> eff_assumps;
        build_eff_hard_assumps(eff_hard, eff_assumps);

        if (objectives_.empty()) {
            if (is_pure_propositional_problem(eff_hard, {}) &&
                is_pure_propositional_problem(eff_assumps, {})) {
                bool fallback_to_smt = false;
                while (true) {
                    ++stats_.solver_checks;
                    auto fr = solve_sat_feasibility(th_, eff_hard, eff_assumps,
                                                    params_.sat_solver, params_.sat_profile,
                                                    params_.timeout_ms);
                    if (fr.status == LBool::UNSAT) {
                        std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen;
                        for (Term* a : fr.unsat_assumptions) {
                            if (seen.insert(a).second) unsat_core_.push_back(a);
                        }
                        model_.available = false;
                        last_result_ = LBool::UNSAT;
                        stats_.last_time_sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                        return LBool::UNSAT;
                    }
                    if (fr.status == LBool::SAT) {
                        model_ = std::move(fr.model);
                        emit_model_hooks(model_);
                        if (!callback_extra_hard_.empty()) {
                            std::vector<Term*> extra;
                            extra.swap(callback_extra_hard_);
                            for (Term* ef : extra) {
                                if (!is_pure_propositional_problem(std::span<Term* const>(&ef, 1), {})) {
                                    fallback_to_smt = true;
                                } else {
                                    eff_hard.push_back(ef);
                                }
                            }
                            if (fallback_to_smt) break;
                            continue;
                        }
                        last_result_ = LBool::SAT;
                        stats_.last_time_sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                        return LBool::SAT;
                    }
                    reason_unknown_ = fr.reason_unknown;
                    model_.available = false;
                    last_result_ = fr.status;
                    stats_.last_time_sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                    return fr.status;
                }
            }
        } else if (objectives_.size() == 1) {
            auto& obj = objectives_[0];
            std::vector<SoftConstraint> direct_softs;
            Rational pb_offset = Rational::zero();
            bool pb_negate = false;
            bool is_pb_sum = false;
            bool eligible = false;

            if (obj.kind == ObjKind::MaxSmt) {
                direct_softs = obj.softs;
                eligible = true;
            } else if (params_.elim_01 && !on_model_cb_) {
                std::vector<Term*> all_h = hard_;
                all_h.insert(all_h.end(), assumptions.begin(), assumptions.end());
                if (try_extract_pb_sum(th_, obj.term, obj.kind == ObjKind::Maximize,
                                       all_h, direct_softs, pb_offset, pb_negate)) {
                    is_pb_sum = true;
                    eligible = true;
                }
            }

            if (eligible &&
                is_pure_propositional_problem(eff_hard, direct_softs) &&
                is_pure_propositional_problem(eff_assumps, {})) {
                // If assumptions/tracked assertions exist, check feasibility first so UNSAT
                // produces exact unsat cores via external SAT backend.
                if (need_assumps) {
                    ++stats_.solver_checks;
                    auto fr = solve_sat_feasibility(th_, eff_hard, eff_assumps,
                                                    params_.sat_solver, params_.sat_profile,
                                                    params_.timeout_ms);
                    if (fr.status == LBool::UNSAT) {
                        std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen;
                        for (Term* a : fr.unsat_assumptions) {
                            if (seen.insert(a).second) unsat_core_.push_back(a);
                        }
                        model_.available = false;
                        last_result_ = LBool::UNSAT;
                        stats_.last_time_sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                        return LBool::UNSAT;
                    }
                    if (fr.status == LBool::UNKNOWN) {
                        reason_unknown_ = fr.reason_unknown;
                        model_.available = false;
                        last_result_ = LBool::UNKNOWN;
                        stats_.last_time_sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                        return LBool::UNKNOWN;
                    }
                }

                std::vector<Term*> sat_hard = eff_hard;
                sat_hard.insert(sat_hard.end(), eff_assumps.begin(), eff_assumps.end());
                MaxSmtConfig sat_cfg;
                sat_cfg.maxlex_enable = params_.maxlex_enable;
                sat_cfg.enable_core_rotate = params_.enable_core_rotate;
                sat_cfg.lp_relaxation = params_.maxres_lp_relaxation;
                sat_cfg.lp_relaxation_rlimit = params_.lp_relaxation_rlimit;
                sat_cfg.elim_01 = params_.elim_01;
                sat_cfg.enable_sat = true;
                sat_cfg.enable_lns = params_.enable_lns;
                sat_cfg.lns_conflicts = params_.lns_conflicts;
                sat_cfg.enable_sls = params_.enable_sls;
                sat_cfg.incremental = params_.incremental;
                sat_cfg.sat_solver = params_.sat_solver;
                sat_cfg.sat_profile = params_.sat_profile;
                sat_cfg.timeout_ms = params_.timeout_ms;
                sat_cfg.rlimit = params_.rlimit;
                sat_cfg.random_seed = params_.random_seed;
                if (on_model_cb_ || params_.dump_models || !params_.solution_prefix.empty()) {
                    sat_cfg.on_model = [this](const OptModelSnapshot& snap) {
                        emit_model_hooks(snap);
                    };
                    sat_cfg.drain_extra_hard = [this]() {
                        std::vector<Term*> out;
                        out.swap(callback_extra_hard_);
                        return out;
                    };
                }

                ++stats_.solver_checks;
                bool fallback_to_smt = false;
                std::vector<Term*> extra_hard;
                auto mr = solve_sat_maxsmt(th_, sat_hard, direct_softs,
                                           params_.maxsat_engine, sat_cfg,
                                           fallback_to_smt, extra_hard);
                if (!fallback_to_smt) {
                    if (is_pb_sum) {
                        if (pb_negate) {
                            obj.lower = mr.upper.negate().add_rational(pb_offset);
                            obj.upper = mr.lower.negate().add_rational(pb_offset);
                        } else {
                            obj.lower = mr.lower.add_rational(pb_offset);
                            obj.upper = mr.upper.add_rational(pb_offset);
                        }
                    } else {
                        obj.lower = mr.lower;
                        obj.upper = mr.upper;
                    }
                    if (mr.status == LBool::UNSAT) {
                        model_.available = false;
                    } else {
                        model_ = snapshot_from_maxsmt_res(mr);
                        if (mr.status == LBool::UNKNOWN) reason_unknown_ = mr.reason_unknown;
                        if (params_.priority == "box") {
                            box_models_.assign(1, model_);
                            box_statuses_.assign(1, mr.status);
                            box_active_ = false; // Match Z3: 1-obj box does not enter cross-check iteration.
                            box_index_ = 0;
                            box_assumps_ = assumptions;
                        }
                    }
                    last_result_ = mr.status;
                    stats_.last_time_sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                    return mr.status;
                }
            }
        }
    }

    // Bit-level pure QF_BV boxed optimization fast path: engaged explicitly when
    // `:opt.bv_box_engine bit_level`, avoiding WorkerState construction and duplicate
    // bit-blasting when there are no tracked assertions, assumptions, or callbacks.
    if (params_.bv_box_engine == "bit_level" && params_.priority == "box" &&
        !on_model_cb_ && !need_assumps && params_.rlimit == 0 && !objectives_.empty()) {
        bool all_bv_opt = true;
        std::vector<BoxObjectiveSpec> bv_specs;
        bv_specs.reserve(objectives_.size());
        for (const auto& obj : objectives_) {
            if (obj.kind == ObjKind::MaxSmt || !obj.term ||
                !obj.term->sort()->real_sort()->is_bitvec_sort()) {
                all_bv_opt = false;
                break;
            }
            bv_specs.push_back({obj.term, obj.kind == ObjKind::Maximize, false});
        }
        if (all_bv_opt && is_pure_qfbv_box_problem(hard_, bv_specs)) {
            BvBoxParallelConfig bv_cfg;
            bv_cfg.threads = params_.bv_box_threads;
            bv_cfg.chunk_bits = params_.bv_box_chunk_bits;
            bv_cfg.timeout_ms = params_.timeout_ms;
            bv_cfg.sat_profile = params_.sat_profile;
            bool fallback = false;
            uint64_t sat_calls = 0;
            auto br = optimize_box_bv_parallel(th_, hard_, bv_specs, bv_cfg, fallback, &sat_calls);
            if (!fallback) {
                stats_.solver_checks += std::max<uint64_t>(1, sat_calls);
                box_models_.assign(objectives_.size(), OptModelSnapshot{});
                box_statuses_.assign(objectives_.size(), LBool::UNKNOWN);
                for (size_t i = 0; i < objectives_.size(); ++i) {
                    objectives_[i].lower = br.results[i].lower;
                    objectives_[i].upper = br.results[i].upper;
                    box_statuses_[i] = br.results[i].status;
                    box_models_[i] = std::move(br.results[i].model);
                }
                if (br.overall == LBool::UNSAT) {
                    model_.available = false;
                    last_result_ = LBool::UNSAT;
                    stats_.last_time_sec = std::chrono::duration<double>(
                        std::chrono::steady_clock::now() - t0).count();
                    return LBool::UNSAT;
                }
                if (br.overall == LBool::UNKNOWN) {
                    reason_unknown_ = br.reason_unknown;
                }
                if (!box_models_.empty()) {
                    if (box_models_[0].available) {
                        model_ = box_models_[0];
                    } else {
                        for (const auto& bm : box_models_) {
                            if (bm.available) { model_ = bm; break; }
                        }
                    }
                    box_active_ = (objectives_.size() > 1);
                    box_index_ = box_active_ ? 1 : 0;
                    box_assumps_ = assumptions;
                    if (model_.available) emit_model_hooks(model_);
                }
                last_result_ = br.overall;
                stats_.last_time_sec = std::chrono::duration<double>(
                    std::chrono::steady_clock::now() - t0).count();
                return br.overall;
            }
        }
    }

    refresh_hard_feature_cache();
    bool has_maxsmt = false;
    bool any_lin = false;
    const bool any_quant_hard = params_.elim_quantifiers && hard_cache_.has_quant;
    bool assumps_linear = hard_cache_.all_linear;
    if (assumps_linear) {
        for (Term* a : assumptions) {
            if (!is_pure_linear_term(a)) { assumps_linear = false; break; }
        }
    }
    for (const auto& obj : objectives_) {
        if (obj.kind == ObjKind::MaxSmt) {
            has_maxsmt = true;
        } else if (params_.priority != "pareto" || objectives_.size() == 1) {
            const bool obj_lin = assumps_linear && obj.term &&
                                 obj.term->sort()->real_sort()->is_numeric_sort() &&
                                 is_pure_linear_term(obj.term);
            if (obj_lin || any_quant_hard) any_lin = true;
        }
    }

    WorkerState& ws = ensure_worker(any_lin, has_maxsmt, assumptions);
    const bool reusing_pareto = (params_.priority == "pareto" &&
                                 objectives_.size() > 1 &&
                                 pareto_active_ &&
                                 ws.pareto_blocks_active &&
                                 ws.pareto_epoch == pareto_epoch_ &&
                                 ws.pareto_assumps == assumptions);
    if (!reusing_pareto) {
        unwind_worker_pareto();
    }

    // Check base satisfiability (using external SAT if the base hard constraints are pure
    // propositional and not reusing Pareto, otherwise on the shared worker).
    if (!reusing_pareto) {
        model_.available = false;
        bool handled_base_via_sat = false;
        if (params_.enable_sat && !params_.incremental && !objectives_.empty()) {
            std::vector<Term*> eff_hard, eff_assumps;
            build_eff_hard_assumps(eff_hard, eff_assumps);
            if (is_pure_propositional_problem(eff_hard, {}) &&
                is_pure_propositional_problem(eff_assumps, {})) {
                handled_base_via_sat = true;
                ++stats_.solver_checks;
                auto fr = solve_sat_feasibility(th_, eff_hard, eff_assumps,
                                                params_.sat_solver, params_.sat_profile,
                                                params_.timeout_ms);
                if (fr.status == LBool::UNSAT) {
                    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen;
                    for (Term* a : fr.unsat_assumptions) {
                        if (seen.insert(a).second) unsat_core_.push_back(a);
                    }
                    last_result_ = LBool::UNSAT;
                    stats_.last_time_sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                    return LBool::UNSAT;
                }
                if (fr.status == LBool::UNKNOWN) {
                    reason_unknown_ = fr.reason_unknown;
                    last_result_ = LBool::UNKNOWN;
                    stats_.last_time_sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                    return LBool::UNKNOWN;
                }
            }
        }
        if (!handled_base_via_sat) {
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
                emit_model_hooks(model_);
                if (!callback_extra_hard_.empty()) {
                    struct ScopedTmpPop {
                        WorkerState& ws;
                        explicit ScopedTmpPop(WorkerState& wstate) : ws(wstate) { ws.push_temp(); }
                        ~ScopedTmpPop() { ws.pop_temp(); }
                    } tmp_sc(ws);
                    while (!callback_extra_hard_.empty()) {
                        (void)ws.tr.clone_declarations();
                        std::vector<Term*> extra;
                        extra.swap(callback_extra_hard_);
                        for (Term* ef : extra) {
                            ws.solver->assert_term(apply_lra_qe_if_needed(
                                ws.solver->theory(), ws.tr.translate_term(ef), ws.elim_quantifiers));
                        }
                        ++stats_.solver_checks;
                        LBool rn = all_a.empty() ? ws.solver->check_sat() : ws.solver->check_sat_assuming(all_a);
                        if (rn == LBool::UNSAT) {
                            capture_worker_unsat_core(ws, assumptions, need_assumps);
                            model_.available = false;
                            last_result_ = LBool::UNSAT;
                            stats_.last_time_sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                            return LBool::UNSAT;
                        }
                        if (rn == LBool::UNKNOWN) {
                            reason_unknown_ = reason_str(ws.solver->reason_unknown());
                            model_.available = false;
                            last_result_ = LBool::UNKNOWN;
                            stats_.last_time_sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                            return LBool::UNKNOWN;
                        }
                        capture_solver_model(*ws.solver, wc, wm, wfis, wunivs, wdz, wfp);
                        copy_model_from(*ws.solver, wc, wm, wfis, wunivs, wdz, wfp);
                        emit_model_hooks(model_);
                    }
                }
                last_result_ = LBool::SAT;
                stats_.last_time_sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                return LBool::SAT;
            }
        }
    }

    LBool res = LBool::UNKNOWN;
    if (params_.priority == "box") {
        res = execute_box(ws, assumptions);
    } else if (params_.priority == "pareto") {
        if (objectives_.size() == 1) {
            res = execute_lex(ws, assumptions);
            if (res == LBool::SAT) {
                pareto_active_ = true;
                pareto1_done_ = true;
                pareto_assumps_ = assumptions;
            }
        } else {
            res = execute_pareto(ws, assumptions);
        }
    } else {
        res = execute_lex(ws, assumptions);
    }
    last_result_ = res;
    stats_.last_time_sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    return res;
}

LBool OptContext::execute_lex(WorkerState& ws, const std::vector<Term*>& assumptions) {
    struct ScopedWorkerPop {
        WorkerState& ws;
        explicit ScopedWorkerPop(WorkerState& wstate) : ws(wstate) { ws.push_temp(); }
        ~ScopedWorkerPop() { ws.pop_temp(); }
    };

    HelixSolver& w = *ws.solver;
    OptSmtConfig cfg = make_optsmt_cfg(ws, true);
    MaxSmtConfig ms_cfg = make_maxsmt_cfg(ws, true);

    // Match Z3's `scoped_lex() == false`: when every objective is MaxSMT under `maxres`
    // (and no dynamic callbacks/incremental cuts are active), preserve learned clauses
    // and conservative aux definitions across lexicographic objectives inside `sc`.
    bool all_maxsmt = !objectives_.empty();
    for (const auto& o : objectives_) {
        if (o.kind != ObjKind::MaxSmt) { all_maxsmt = false; break; }
    }
    if (all_maxsmt && params_.maxsat_engine == "maxres" && !on_model_cb_ && !params_.incremental) {
        ms_cfg.preserve_clauses = true;
    }

    LBool overall = LBool::SAT;
    constexpr uint32_t kMaxLexRestarts = 64;
    for (uint32_t lex_round = 0; lex_round < kMaxLexRestarts; ++lex_round) {
        overall = LBool::SAT;
        bool need_restart = false;
        {
            ScopedWorkerPop sc(ws);
            for (const auto& [_, tl] : tracked_) w.assert_term(ws.tr.translate_term(tl));
            for (Term* a : assumptions) w.assert_term(ws.tr.translate_term(a));

            bool have_any_model = false;
            std::vector<std::pair<Term*, bool>> w_unb_objs;

            auto leave_unrestricted_from = [&](size_t start_idx) {
                for (size_t k = start_idx; k < objectives_.size(); ++k) {
                    auto& ko = objectives_[k];
                    if (ko.kind == ObjKind::MaxSmt) {
                        Rational tot = Rational::zero();
                        for (const auto& sc_it : ko.softs) tot = tot.add(sc_it.weight);
                        ko.lower = OptValue::zero();
                        ko.upper = OptValue::from_rational(tot);
                    } else if (ko.term && ko.term->sort()->real_sort()->is_bitvec_sort()) {
                        uint32_t bw = ko.term->sort()->real_sort()->bitvec_width();
                        ko.lower = OptValue::zero();
                        ko.upper = OptValue::from_rational(Rational::value_of(BigInt::pow2(bw) - BigInt::one()));
                    } else {
                        ko.lower = OptValue::neg_inf();
                        ko.upper = OptValue::pos_inf();
                    }
                }
            };

            for (size_t i = 0; i < objectives_.size(); ++i) {
                auto& obj = objectives_[i];
                const bool is_last = (i + 1 == objectives_.size());
                const size_t hard_before = hard_.size();
                ++stats_.solver_checks;

                if (!w_unb_objs.empty() && !params_.lex_after_unbounded) {
                    leave_unrestricted_from(i);
                    break;
                }

                if (obj.kind == ObjKind::MaxSmt) {
                    std::vector<SoftConstraint> wsofts;
                    wsofts.reserve(obj.softs.size());
                    for (const auto& sc_item : obj.softs) {
                        wsofts.push_back({ws.tr.translate_term(sc_item.formula), sc_item.weight});
                    }

                    if (!w_unb_objs.empty() && params_.lex_after_unbounded) {
                        if (wsofts.empty()) {
                            obj.lower = OptValue::zero();
                            obj.upper = OptValue::zero();
                            continue;
                        }
                        BigInt denom_lcm = BigInt::one();
                        for (const auto& sw : wsofts) {
                            denom_lcm = BigInt::lcm(denom_lcm, sw.weight.denominator());
                        }
                        BigInt total = BigInt::zero();
                        for (const auto& sw : wsofts) {
                            total += sw.weight.mul(Rational::value_of(denom_lcm)).numerator();
                        }
                        OptSmtConfig probe_cfg;
                        probe_cfg.bisect_rounds = params_.bisect_rounds;
                        probe_cfg.engine = params_.optsmt_engine;
                        Term* cost_term = build_soft_cost_term(w.theory(), wsofts);
                        Sort* cs = cost_term->sort();
                        Sort* cs2[2] = {cs, cs};

                        OptSmtResult best_witness;
                        auto reaches_inf = [&](const BigInt& cap) -> LBool {
                            w.push(1);
                            Rational cap_r = Rational::value_of(cap, denom_lcm);
                            w.assert_term(w.theory().term(w.theory().get_function(smtlib::LEQ, cs2),
                                                          cost_term, w.theory().constant(cap_r, cs)));
                            OptSmtResult pr;
                            bool is_unb = false;
                            if (w_unb_objs.size() == 1) {
                                Term* u0 = w_unb_objs[0].first;
                                bool u0_pos = w_unb_objs[0].second;
                                bool pure_lin_u = is_pure_linear_problem(w.get_assertions(), u0);
                                pr = optimize_objective(w, u0, u0_pos, probe_cfg, false, pure_lin_u);
                                is_unb = (pr.status == LBool::SAT) &&
                                         (u0_pos ? pr.upper.is_pos_inf() : pr.lower.is_neg_inf());
                            } else {
                                Theory& wth = w.theory();
                                bool any_real = false;
                                for (const auto& [ut, _] : w_unb_objs) {
                                    if (ut->sort()->real_sort()->is_real_sort()) { any_real = true; break; }
                                }
                                Sort* t_sort = any_real ? wth.real_sort() : wth.int_sort();
                                static std::atomic<uint64_t> soft_unb_t_ctr{0};
                                Term* t_var = wth.term(wth.get_or_create_fresh_aux_fun(
                                    "@opt_unb_soft_t_" + std::to_string(soft_unb_t_ctr.fetch_add(1, std::memory_order_relaxed)),
                                    {}, t_sort));
                                Sort* ts2[2] = {t_sort, t_sort};
                                Sort* i1[1] = {wth.int_sort()};
                                for (const auto& [ut, upos] : w_unb_objs) {
                                    Term* u_signed = ut;
                                    if (!upos) {
                                        Sort* u1[1] = {ut->sort()};
                                        u_signed = wth.term(wth.get_function(smtlib::MINUS, u1), ut);
                                    }
                                    if (!u_signed->sort()->real_sort()->equals_sort(t_sort)) {
                                        u_signed = wth.term(wth.get_function(smtlib::TO_REAL, i1), u_signed);
                                    }
                                    w.assert_term(wth.term(wth.get_function(smtlib::LEQ, ts2), t_var, u_signed));
                                }
                                bool pure_lin_t = is_pure_linear_problem(w.get_assertions(), t_var);
                                pr = optimize_objective(w, t_var, true, probe_cfg, false, pure_lin_t);
                                is_unb = (pr.status == LBool::SAT) && pr.upper.is_pos_inf();
                            }
                            w.pop(1);
                            if (pr.status == LBool::UNKNOWN) return LBool::UNKNOWN;
                            if (is_unb) {
                                best_witness = std::move(pr);
                                return LBool::SAT;
                            }
                            return LBool::UNSAT;
                        };

                        BigInt lo = BigInt::zero();
                        BigInt hi = total;
                        LBool r0 = reaches_inf(BigInt::zero());
                        if (r0 == LBool::SAT) {
                            hi = BigInt::zero();
                        } else if (r0 == LBool::UNKNOWN) {
                            overall = LBool::UNKNOWN;
                            reason_unknown_ = "lex_after_unbounded maxsmt probe unknown";
                            break;
                        } else {
                            while (lo + BigInt::one() < hi) {
                                BigInt mid = (lo + hi) / BigInt(2);
                                LBool rm = reaches_inf(mid);
                                if (rm == LBool::SAT) hi = mid;
                                else if (rm == LBool::UNSAT) lo = mid;
                                else { overall = LBool::UNKNOWN; reason_unknown_ = "lex_after_unbounded maxsmt probe unknown"; break; }
                            }
                            if (overall == LBool::UNKNOWN) break;
                            if (!best_witness.have_model) reaches_inf(hi);
                        }
                        Rational opt_r = Rational::value_of(hi, denom_lcm);
                        obj.lower = OptValue::from_rational(opt_r);
                        obj.upper = OptValue::from_rational(opt_r);
                        if (best_witness.have_model) {
                            copy_model_from(w, best_witness.const_model, best_witness.model_string,
                                            best_witness.func_interps, best_witness.sort_universes,
                                            best_witness.div_zero_interps, best_witness.fp_partial_interps);
                            have_any_model = true;
                        }
                        if (!is_last) {
                            w.assert_term(w.theory().term(w.theory().get_function(smtlib::LEQ, cs2),
                                                          cost_term, w.theory().constant(opt_r, cs)));
                        }
                        continue;
                    }

                    auto mr = solve_maxsmt(w, wsofts, params_.maxsat_engine, !is_last, nullptr, ms_cfg);
                    if (i > 0 && hard_.size() > hard_before) {
                        need_restart = true;
                        break;
                    }
                    obj.lower = mr.lower;
                    obj.upper = mr.upper;
                    if (mr.status == LBool::UNSAT) {
                        overall = LBool::UNSAT;
                        break;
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
                const bool is_max = (obj.kind == ObjKind::Maximize);

                // If one or more earlier objectives were unbounded, compute the limit of this
                // objective as all earlier unbounded objectives simultaneously tend to +-oo.
                if (!w_unb_objs.empty() && params_.lex_after_unbounded) {
                    auto or_res = optimize_lex_after_unbounded(w, w_unb_objs,
                                                               wobj, is_max, cfg, !is_last);
                    obj.lower = or_res.lower;
                    obj.upper = or_res.upper;
                    if (or_res.status == LBool::UNSAT) { overall = LBool::UNSAT; break; }
                    if (or_res.have_model && (or_res.status == LBool::SAT || !have_any_model)) {
                        copy_model_from(w, or_res.const_model, or_res.model_string,
                                        or_res.func_interps, or_res.sort_universes, or_res.div_zero_interps,
                                        or_res.fp_partial_interps);
                        have_any_model = true;
                    }
                    if (or_res.status == LBool::UNKNOWN) {
                        overall = LBool::UNKNOWN;
                        reason_unknown_ = or_res.reason_unknown;
                        break;
                    }
                    // Match Z3 (`opt_context.cpp:652-655`): if an objective after an unbounded
                    // objective could not be tightened to a single point value (non-trivial
                    // interval), stop optimizing further objectives and leave them unrestricted.
                    if (!is_last && obj.lower != obj.upper) {
                        leave_unrestricted_from(i + 1);
                        break;
                    }
                    if (!is_last && !obj.lower.is_finite()) {
                        w_unb_objs.emplace_back(wobj, obj.upper.is_pos_inf());
                    }
                    continue;
                }

                // Automatic 0-1 LIA sum (`pb_sum`) -> MaxSAT rewriting.
                if (params_.elim_01 && !params_.incremental && !on_model_cb_) {
                    std::vector<SoftConstraint> pb_softs;
                    Rational pb_offset = Rational::zero();
                    bool pb_negate = false;
                    if (try_extract_pb_sum(w.theory(), wobj, is_max, w.get_assertions(),
                                           pb_softs, pb_offset, pb_negate)) {
                        const bool pure_prop = is_pure_propositional_problem(w.get_assertions(), pb_softs);
                        auto mr = solve_maxsmt(w, pb_softs, params_.maxsat_engine,
                                               pure_prop && !is_last, nullptr, ms_cfg);
                        if (pb_negate) {
                            obj.lower = mr.upper.negate().add_rational(pb_offset);
                            obj.upper = mr.lower.negate().add_rational(pb_offset);
                        } else {
                            obj.lower = mr.lower.add_rational(pb_offset);
                            obj.upper = mr.upper.add_rational(pb_offset);
                        }
                        if (mr.status == LBool::UNSAT) { overall = LBool::UNSAT; break; }
                        if (mr.status == LBool::SAT) {
                            copy_model_from(w, mr.const_model, mr.model_string,
                                            mr.func_interps, mr.sort_universes, mr.div_zero_interps,
                                            mr.fp_partial_interps);
                            have_any_model = true;
                            if (!pure_prop && !is_last && obj.lower == obj.upper && obj.lower.is_finite()) {
                                Sort* os = wobj->sort()->real_sort();
                                w.assert_term(w.theory().mk_eq(wobj, w.theory().constant(obj.lower.finite, os)));
                            }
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

                    // Automatic min-max of 0-1 sums rewriting.
                    OptSmtResult mm_res;
                    if (try_solve_minmax_of_sums(w, wobj, is_max, params_.maxsat_engine,
                                                 ms_cfg, !is_last, mm_res)) {
                        obj.lower = mm_res.lower;
                        obj.upper = mm_res.upper;
                        if (mm_res.status == LBool::UNSAT) { overall = LBool::UNSAT; break; }
                        if (mm_res.have_model && (mm_res.status == LBool::SAT || !have_any_model)) {
                            copy_model_from(w, mm_res.const_model, mm_res.model_string,
                                            mm_res.func_interps, mm_res.sort_universes, mm_res.div_zero_interps,
                                            mm_res.fp_partial_interps);
                            have_any_model = true;
                        }
                        if (mm_res.status == LBool::UNKNOWN) {
                            overall = LBool::UNKNOWN;
                            reason_unknown_ = mm_res.reason_unknown;
                            break;
                        }
                        continue;
                    }
                }

                bool pure_lin = is_pure_linear_problem(w.get_assertions(), wobj);
                auto or_res = optimize_objective(w, wobj, is_max, cfg, !is_last, pure_lin);
                if (i > 0 && hard_.size() > hard_before) {
                    need_restart = true;
                    break;
                }
                obj.lower = or_res.lower;
                obj.upper = or_res.upper;

                if (or_res.status == LBool::UNSAT) {
                    overall = LBool::UNSAT;
                    break;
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
                if (w_unb_objs.empty() &&
                    ((is_max && obj.upper.is_pos_inf()) || (!is_max && obj.lower.is_neg_inf()))) {
                    w_unb_objs.emplace_back(wobj, is_max);
                }
            }
        }
        // Sync any callback-injected hard constraints into the base scope outside `sc`.
        callback_extra_hard_.clear();
        if (ws.synced_hard_count < hard_.size()) {
            ws.sync_slice(*this, tracked_.size(), hard_.size(), init_vals_.size(), /*clone_decls=*/true);
        }
        if (!need_restart) break;
    }
    return overall;
}

LBool OptContext::execute_box(WorkerState& ws, const std::vector<Term*>& assumptions) {
    struct ScopedWorkerPop {
        WorkerState& ws;
        explicit ScopedWorkerPop(WorkerState& wstate) : ws(wstate) { ws.push_temp(); }
        ~ScopedWorkerPop() { ws.pop_temp(); }
    };

    HelixSolver& w = *ws.solver;
    ScopedWorkerPop base_sc(ws);
    for (const auto& [_, tl] : tracked_) w.assert_term(ws.tr.translate_term(tl));
    for (Term* a : assumptions) w.assert_term(ws.tr.translate_term(a));

    OptSmtConfig cfg = make_optsmt_cfg(ws, true);
    MaxSmtConfig ms_cfg = make_maxsmt_cfg(ws, true);
    const auto box_start = std::chrono::steady_clock::now();
    struct ScopedBoxTimeoutRestore {
        HelixSolver& s;
        int64_t orig_ms = 0;
        bool active = false;
        ScopedBoxTimeoutRestore(HelixSolver& solver, int64_t orig) : s(solver), orig_ms(orig) {}
        ~ScopedBoxTimeoutRestore() {
            if (active) s.set_option(":timeout", orig_ms);
        }
    } box_tmo_restore(w, params_.timeout_ms);
    auto clamp_box_budget = [&]() -> bool {
        if (params_.timeout_ms <= 0) return true;
        int64_t elapsed = std::chrono::duration_cast<std::chrono::milliseconds>(
            std::chrono::steady_clock::now() - box_start).count();
        int64_t rem = params_.timeout_ms - elapsed;
        if (rem <= 0) return false;
        cfg.timeout_ms = rem;
        ms_cfg.timeout_ms = rem;
        w.set_option(":timeout", rem);
        box_tmo_restore.active = true;
        return true;
    };

    const size_t n_obj = objectives_.size();
    box_models_.assign(n_obj, OptModelSnapshot{});
    box_statuses_.assign(n_obj, LBool::UNKNOWN);
    box_active_ = false;
    box_index_ = 0;
    box_assumps_ = assumptions;

    LBool overall = LBool::SAT;

    auto finalize_box_state = [&]() {
        if (overall != LBool::UNSAT && !box_models_.empty()) {
            // Set model_ = box_models_[0] (or first available witness model).
            // Match Z3: cross-check iteration only activates for multi-objective (> 1) box.
            if (box_models_[0].available) {
                model_ = box_models_[0];
            } else {
                for (const auto& bm : box_models_) {
                    if (bm.available) { model_ = bm; break; }
                }
            }
            box_active_ = (n_obj > 1);
            box_index_ = box_active_ ? 1 : 0;
        }
    };

    // Bit-level pure QF_BV boxed optimization inside execute_box (handles tracked
    // assertions, per-call assumptions, and mixed BV + MaxSMT box problems when
    // `:opt.bv_box_engine bit_level`).
    std::vector<bool> pre_solved(n_obj, false);
    if (params_.bv_box_engine == "bit_level" && !on_model_cb_ && params_.rlimit == 0) {
        std::vector<BoxObjectiveSpec> bv_specs;
        std::vector<size_t> bv_to_obj;
        for (size_t i = 0; i < n_obj; ++i) {
            const auto& obj = objectives_[i];
            if (obj.kind == ObjKind::MaxSmt || !obj.term ||
                !obj.term->sort()->real_sort()->is_bitvec_sort()) {
                continue;
            }
            bv_specs.push_back({ws.tr.translate_term(obj.term), obj.kind == ObjKind::Maximize, false});
            bv_to_obj.push_back(i);
        }
        auto base_asserts = w.get_assertions();
        if (!bv_specs.empty() && is_pure_qfbv_box_problem(base_asserts, bv_specs)) {
            if (!clamp_box_budget()) {
                overall = LBool::UNKNOWN;
                reason_unknown_ = "timeout";
                finalize_box_state();
                return overall;
            }
            BvBoxParallelConfig bv_cfg;
            bv_cfg.threads = params_.bv_box_threads;
            bv_cfg.chunk_bits = params_.bv_box_chunk_bits;
            bv_cfg.timeout_ms = cfg.timeout_ms;
            bv_cfg.sat_profile = params_.sat_profile;
            bool fallback = false;
            uint64_t sat_calls = 0;
            auto br = optimize_box_bv_parallel(w.theory(), base_asserts, bv_specs, bv_cfg, fallback, &sat_calls);
            if (!fallback) {
                stats_.solver_checks += std::max<uint64_t>(1, sat_calls);
                for (size_t k = 0; k < bv_to_obj.size(); ++k) {
                    size_t oi = bv_to_obj[k];
                    objectives_[oi].lower = br.results[k].lower;
                    objectives_[oi].upper = br.results[k].upper;
                    box_statuses_[oi] = br.results[k].status;
                    if (br.results[k].model.available) {
                        box_models_[oi] = translate_model_snapshot(w, br.results[k].model);
                    }
                    pre_solved[oi] = true;
                }
                if (br.overall == LBool::UNSAT) return LBool::UNSAT;
                if (br.overall == LBool::UNKNOWN) {
                    overall = LBool::UNKNOWN;
                    reason_unknown_ = br.reason_unknown;
                }
                bool all_done = true;
                for (size_t i = 0; i < n_obj; ++i) {
                    if (!pre_solved[i]) { all_done = false; break; }
                }
                if (all_done) {
                    finalize_box_state();
                    return overall;
                }
            }
        }
    }

    // Symba-style cooperative solving for non-MaxSMT box objectives on the shared worker
    // (disabled when a dynamic on_model callback is registered so per-objective restarts
    // can guarantee every box model respects dynamically added hard constraints).
    if (params_.optsmt_engine == "symba" && !on_model_cb_) {
        std::vector<BoxObjectiveSpec> specs;
        std::vector<size_t> spec_to_obj;
        auto base_asserts = w.get_assertions();
        for (size_t i = 0; i < n_obj; ++i) {
            if (pre_solved[i]) continue;
            const auto& obj = objectives_[i];
            if (obj.kind == ObjKind::MaxSmt) continue;
            Term* wobj = ws.tr.translate_term(obj.term);
            bool pure_lin = is_pure_linear_problem(base_asserts, wobj);
            specs.push_back({wobj, obj.kind == ObjKind::Maximize, pure_lin});
            spec_to_obj.push_back(i);
        }
        if (specs.size() >= 2) {
            if (!clamp_box_budget()) {
                overall = LBool::UNKNOWN;
                reason_unknown_ = "timeout";
                finalize_box_state();
                return overall;
            }
            ++stats_.solver_checks;
            auto sr = optimize_box_symba(w, specs, cfg);
            OptModelSnapshot fallback_snap;
            if (sr.have_model) {
                fallback_snap = translate_model_from(w, sr.const_model, sr.model_string,
                                                     sr.func_interps, sr.sort_universes,
                                                     sr.div_zero_interps, sr.fp_partial_interps);
            }
            for (size_t k = 0; k < spec_to_obj.size(); ++k) {
                size_t oi = spec_to_obj[k];
                auto& obj = objectives_[oi];
                obj.lower = sr.results[k].lower;
                obj.upper = sr.results[k].upper;
                box_statuses_[oi] = sr.results[k].status;
                if (sr.results[k].model.available) {
                    box_models_[oi] = translate_model_snapshot(w, sr.results[k].model);
                } else if (fallback_snap.available) {
                    box_models_[oi] = fallback_snap;
                }
            }
            if (sr.overall == LBool::UNSAT) return LBool::UNSAT;
            if (sr.overall == LBool::UNKNOWN) {
                overall = LBool::UNKNOWN;
                reason_unknown_ = sr.reason_unknown;
            }
            // Solve any remaining MaxSmt objectives on the same shared worker.
            for (size_t i = 0; i < n_obj; ++i) {
                auto& obj = objectives_[i];
                if (obj.kind != ObjKind::MaxSmt) continue;
                if (!clamp_box_budget()) {
                    overall = LBool::UNKNOWN;
                    reason_unknown_ = "timeout";
                    break;
                }
                const size_t hard_before = hard_.size();
                {
                    ScopedWorkerPop obj_sc(ws);
                    ++stats_.solver_checks;
                    std::vector<SoftConstraint> wsofts;
                    wsofts.reserve(obj.softs.size());
                    for (const auto& sc_item : obj.softs) {
                        wsofts.push_back({ws.tr.translate_term(sc_item.formula), sc_item.weight});
                    }
                    auto mr = solve_maxsmt(w, wsofts, params_.maxsat_engine, false, nullptr, ms_cfg);
                    obj.lower = mr.lower;
                    obj.upper = mr.upper;
                    box_statuses_[i] = mr.status;
                    if (mr.status == LBool::UNSAT) return LBool::UNSAT;
                    if (!mr.const_model.empty() || !mr.model_string.empty()) {
                        box_models_[i] = translate_model_from(w, mr.const_model, mr.model_string,
                                                              mr.func_interps, mr.sort_universes,
                                                              mr.div_zero_interps, mr.fp_partial_interps);
                    }
                    if (mr.status == LBool::UNKNOWN) {
                        overall = LBool::UNKNOWN;
                        reason_unknown_ = mr.reason_unknown;
                    }
                }
                for (size_t hi = hard_before; hi < hard_.size(); ++hi) {
                    ws.tr.clone_declarations();
                    w.assert_term(apply_lra_qe_if_needed(w.theory(), ws.tr.translate_term(hard_[hi]), ws.elim_quantifiers));
                }
            }
            finalize_box_state();
            return overall;
        }
    }

    const LBool pre_overall = overall;
    const std::string pre_reason = reason_unknown_;
    constexpr uint32_t kMaxBoxRestarts = 64;
    bool exhausted_restarts = true;
    for (uint32_t box_round = 0; box_round < kMaxBoxRestarts; ++box_round) {
        overall = pre_overall;
        reason_unknown_ = pre_reason;
        bool need_restart = false;
        for (size_t i = 0; i < n_obj; ++i) {
            if (pre_solved[i]) continue;
            if (!clamp_box_budget()) {
                overall = LBool::UNKNOWN;
                reason_unknown_ = "timeout";
                break;
            }
            auto& obj = objectives_[i];
            const size_t hard_before = hard_.size();
            {
                ScopedWorkerPop obj_sc(ws);
                ++stats_.solver_checks;

                if (obj.kind == ObjKind::MaxSmt) {
                    std::vector<SoftConstraint> wsofts;
                    wsofts.reserve(obj.softs.size());
                    for (const auto& sc_item : obj.softs) {
                        wsofts.push_back({ws.tr.translate_term(sc_item.formula), sc_item.weight});
                    }
                    auto mr = solve_maxsmt(w, wsofts, params_.maxsat_engine, false, nullptr, ms_cfg);
                    obj.lower = mr.lower;
                    obj.upper = mr.upper;
                    box_statuses_[i] = mr.status;
                    if (mr.status == LBool::UNSAT) return LBool::UNSAT;
                    if (!mr.const_model.empty() || !mr.model_string.empty()) {
                        box_models_[i] = translate_model_from(w, mr.const_model, mr.model_string,
                                                              mr.func_interps, mr.sort_universes,
                                                              mr.div_zero_interps, mr.fp_partial_interps);
                    }
                    if (mr.status == LBool::UNKNOWN) {
                        overall = LBool::UNKNOWN;
                        reason_unknown_ = mr.reason_unknown;
                    }
                } else {
                    Term* wobj = ws.tr.translate_term(obj.term);
                    const bool is_max = (obj.kind == ObjKind::Maximize);
                    bool solved_via_rewrite = false;

                    if (params_.elim_01 && !params_.incremental && !on_model_cb_) {
                        std::vector<SoftConstraint> pb_softs;
                        Rational pb_offset = Rational::zero();
                        bool pb_negate = false;
                        if (try_extract_pb_sum(w.theory(), wobj, is_max, w.get_assertions(),
                                               pb_softs, pb_offset, pb_negate)) {
                            solved_via_rewrite = true;
                            auto mr = solve_maxsmt(w, pb_softs, params_.maxsat_engine, false, nullptr, ms_cfg);
                            if (pb_negate) {
                                obj.lower = mr.upper.negate().add_rational(pb_offset);
                                obj.upper = mr.lower.negate().add_rational(pb_offset);
                            } else {
                                obj.lower = mr.lower.add_rational(pb_offset);
                                obj.upper = mr.upper.add_rational(pb_offset);
                            }
                            box_statuses_[i] = mr.status;
                            if (mr.status == LBool::UNSAT) return LBool::UNSAT;
                            if (!mr.const_model.empty() || !mr.model_string.empty()) {
                                box_models_[i] = translate_model_from(w, mr.const_model, mr.model_string,
                                                                      mr.func_interps, mr.sort_universes,
                                                                      mr.div_zero_interps, mr.fp_partial_interps);
                            }
                            if (mr.status == LBool::UNKNOWN) {
                                overall = LBool::UNKNOWN;
                                reason_unknown_ = mr.reason_unknown;
                            }
                        } else {
                            OptSmtResult mm_res;
                            if (try_solve_minmax_of_sums(w, wobj, is_max, params_.maxsat_engine,
                                                         ms_cfg, false, mm_res)) {
                                solved_via_rewrite = true;
                                obj.lower = mm_res.lower;
                                obj.upper = mm_res.upper;
                                box_statuses_[i] = mm_res.status;
                                if (mm_res.status == LBool::UNSAT) return LBool::UNSAT;
                                if (mm_res.have_model) {
                                    box_models_[i] = translate_model_from(w, mm_res.const_model, mm_res.model_string,
                                                                          mm_res.func_interps, mm_res.sort_universes,
                                                                          mm_res.div_zero_interps, mm_res.fp_partial_interps);
                                }
                                if (mm_res.status == LBool::UNKNOWN) {
                                    overall = LBool::UNKNOWN;
                                    reason_unknown_ = mm_res.reason_unknown;
                                }
                            }
                        }
                    }

                    if (!solved_via_rewrite) {
                        bool pure_lin = is_pure_linear_problem(w.get_assertions(), wobj);
                        auto or_res = optimize_objective(w, wobj, is_max, cfg, false, pure_lin);
                        obj.lower = or_res.lower;
                        obj.upper = or_res.upper;
                        box_statuses_[i] = or_res.status;
                        if (or_res.status == LBool::UNSAT) return LBool::UNSAT;
                        if (or_res.have_model) {
                            box_models_[i] = translate_model_from(w, or_res.const_model, or_res.model_string,
                                                                  or_res.func_interps, or_res.sort_universes,
                                                                  or_res.div_zero_interps, or_res.fp_partial_interps);
                        }
                        if (or_res.status == LBool::UNKNOWN) {
                            overall = LBool::UNKNOWN;
                            reason_unknown_ = or_res.reason_unknown;
                        }
                    }
                }
            }
            if (hard_.size() > hard_before) {
                (void)ws.tr.clone_declarations();
                for (size_t hi = hard_before; hi < hard_.size(); ++hi) {
                    w.assert_term(apply_lra_qe_if_needed(w.theory(), ws.tr.translate_term(hard_[hi]), ws.elim_quantifiers));
                }
                callback_extra_hard_.clear();
                if (i > 0) {
                    // Earlier box objectives/models may violate the newly injected constraints; re-solve all.
                    need_restart = true;
                    break;
                }
            }
        }
        if (!need_restart) {
            exhausted_restarts = false;
            break;
        }
    }
    if (exhausted_restarts) {
        overall = LBool::UNKNOWN;
        reason_unknown_ = "box callback restart limit reached";
    }

    finalize_box_state();
    return overall;
}

LBool OptContext::execute_pareto(WorkerState& ws, const std::vector<Term*>& assumptions) {
    HelixSolver& w = *ws.solver;
    std::vector<Term*> scan_terms;
    scan_terms.reserve(hard_.size() + assumptions.size() + objectives_.size());
    for (Term* hf : hard_) scan_terms.push_back(hf);
    for (Term* a : assumptions) scan_terms.push_back(a);
    std::vector<SoftConstraint> all_softs;
    for (const auto& obj : objectives_) {
        if (obj.kind == ObjKind::MaxSmt) {
            for (const auto& sc : obj.softs) all_softs.push_back(sc);
        } else if (obj.term) {
            scan_terms.push_back(th_.mk_eq(obj.term, obj.term));
        }
    }
    const bool use_bv_cost = terms_use_bv_cost(th_, scan_terms, all_softs);
    bool has_real_obj = false;
    for (const auto& obj : objectives_) {
        if (obj.kind != ObjKind::MaxSmt && obj.term && obj.term->sort()->real_sort()->is_real_sort()) {
            has_real_obj = true;
            break;
        }
    }

    OptSmtConfig opt_cfg = make_optsmt_cfg(ws, false);
    MaxSmtConfig ms_cfg = make_maxsmt_cfg(ws, false);
    const auto pareto_start = std::chrono::steady_clock::now();
    auto pareto_timed_out = [&]() -> bool {
        if (params_.timeout_ms <= 0) return false;
        int64_t elapsed = std::chrono::duration_cast<std::chrono::milliseconds>(
            std::chrono::steady_clock::now() - pareto_start).count();
        if (elapsed >= params_.timeout_ms) return true;
        int64_t rem = params_.timeout_ms - elapsed;
        opt_cfg.timeout_ms = rem;
        ms_cfg.timeout_ms = rem;
        return false;
    };

    constexpr uint32_t kMaxParetoCallbackRestarts = 64;
    for (uint32_t cb_round = 0; cb_round < kMaxParetoCallbackRestarts; ++cb_round) {
        if (!ws.pareto_blocks_active ||
            ws.pareto_epoch != pareto_epoch_ ||
            ws.pareto_assumps != assumptions) {
            unwind_worker_pareto();
            if (ws.synced_hard_count < hard_.size() ||
                ws.synced_tracked_count < tracked_.size() ||
                ws.synced_init_count < init_vals_.size()) {
                ws.sync_slice(*this, tracked_.size(), hard_.size(), init_vals_.size(), /*clone_decls=*/true);
            }
            ws.push_temp();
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

        // Generalized dominating-cone jump (matching Z3's `maximize_in_cone` across
        // Int, Real, BV, and MaxSMT objectives): inside `{ x : forall i, f_i(x) >= cur[i] }`,
        // sequentially maximize each objective to jump straight onto the Pareto frontier.
        enum class ConeOutcome : uint8_t { Ok, Unbounded, OpenSupremum, Unknown };
        std::string cone_unknown_reason;
        auto run_cone_step = [&]() -> ConeOutcome {
            if (!params_.pareto_cone_step || w_objs.empty()) return ConeOutcome::Ok;
            if (pareto_timed_out()) {
                cone_unknown_reason = "timeout";
                return ConeOutcome::Unknown;
            }
            ConeOutcome outcome = ConeOutcome::Ok;
            w.push(1);
            for (size_t i = 0; i < w_objs.size(); ++i) {
                w.assert_term(mk_no_worse(w.theory(), w_objs[i], cur[i], use_bv_cost));
            }
            for (size_t i = 0; i < w_objs.size(); ++i) {
                if (pareto_timed_out()) {
                    cone_unknown_reason = "timeout";
                    outcome = ConeOutcome::Unknown;
                    break;
                }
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
                        if (mr.status == LBool::UNKNOWN) {
                            cone_unknown_reason = mr.reason_unknown;
                            outcome = ConeOutcome::Unknown;
                        }
                        break;
                    }
                    continue;
                }
                bool pure_lin = is_pure_linear_problem(w.get_assertions(), wobj.term);
                bool is_max = (wobj.kind == ObjKind::Maximize);
                auto or_res = optimize_objective(w, wobj.term, is_max, opt_cfg, true, pure_lin);
                if (or_res.status == LBool::UNKNOWN) {
                    const OptValue& opt_v = is_max ? or_res.upper : or_res.lower;
                    if (opt_v.has_eps()) {
                        // Objective reached an unattained open supremum inside the dominating cone.
                        outcome = ConeOutcome::OpenSupremum;
                        continue;
                    }
                    cone_unknown_reason = or_res.reason_unknown;
                    outcome = ConeOutcome::Unknown;
                    break;
                }
                if (or_res.status != LBool::SAT) break;
                const OptValue& opt_v = is_max ? or_res.upper : or_res.lower;
                if (!opt_v.is_finite()) {
                    outcome = ConeOutcome::Unbounded;
                    break;
                }
                if (opt_v.has_eps()) {
                    outcome = ConeOutcome::OpenSupremum;
                    continue;
                }
                cur[i] = opt_v;
                if (or_res.have_model) {
                    best_c = std::move(or_res.const_model);
                    best_ms = std::move(or_res.model_string);
                    best_fis = std::move(or_res.func_interps);
                    best_univs = std::move(or_res.sort_universes);
                    best_dz = std::move(or_res.div_zero_interps);
                    best_fp = std::move(or_res.fp_partial_interps);
                }
            }
            w.pop(1);
            return outcome;
        };

        ConeOutcome last_cone = ConeOutcome::Ok;
        if (has_real_obj) {
            last_cone = run_cone_step();
            if (last_cone == ConeOutcome::Unbounded) {
                reason_unknown_ = "pareto frontier is unbounded";
                return LBool::UNKNOWN;
            }
            if (last_cone == ConeOutcome::Unknown) {
                reason_unknown_ = cone_unknown_reason.empty() ? "incomplete" : cone_unknown_reason;
                return LBool::UNKNOWN;
            }
        }

        constexpr uint32_t kMaxClimb = 10000;
        bool proven_optimal = false;
        for (uint32_t step = 0; step < kMaxClimb; ++step) {
            if (pareto_timed_out()) {
                reason_unknown_ = "timeout";
                return LBool::UNKNOWN;
            }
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
                if (last_cone == ConeOutcome::OpenSupremum) {
                    w.pop(1);
                    reason_unknown_ = "pareto frontier has an unattained open supremum";
                    return LBool::UNKNOWN;
                }
                eval_all();
                capture_solver_model(w, best_c, best_ms, best_fis, best_univs, best_dz, best_fp);
                w.pop(1);
                // Match Z3's GIA: once a model is dominated, jump straight onto the
                // Pareto frontier inside the dominating cone (for Int, Real, BV, MaxSMT).
                if (has_real_obj || step == 0) {
                    last_cone = run_cone_step();
                    if (last_cone == ConeOutcome::Unbounded) {
                        reason_unknown_ = "pareto frontier is unbounded";
                        return LBool::UNKNOWN;
                    }
                    if (last_cone == ConeOutcome::Unknown) {
                        reason_unknown_ = cone_unknown_reason.empty() ? "incomplete" : cone_unknown_reason;
                        return LBool::UNKNOWN;
                    }
                }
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

        for (size_t i = 0; i < objectives_.size(); ++i) {
            objectives_[i].lower = cur[i];
            objectives_[i].upper = cur[i];
        }
        copy_model_from(w, best_c, best_ms, best_fis, best_univs, best_dz, best_fp);
        emit_model_hooks(model_);

        if (!callback_extra_hard_.empty()) {
            std::vector<Term*> extra;
            extra.swap(callback_extra_hard_);
            bool model_violated = false;
            for (Term* ef : extra) {
                if (evaluate_in_model(ef) != th_.true_term()) {
                    model_violated = true;
                    break;
                }
            }
            // Unwind the temporary Pareto scope before syncing callback-injected hard
            // constraints into the base scope so they are never lost on a subsequent pop.
            unwind_worker_pareto();
            ws.sync_slice(*this, tracked_.size(), hard_.size(), init_vals_.size(), /*clone_decls=*/true);
            if (model_violated) {
                continue;
            }
        }

        pareto_active_ = true;
        pareto_assumps_ = assumptions;
        pareto_points_.push_back(cur);
        return LBool::SAT;
    }

    reason_unknown_ = "pareto callback restart limit reached";
    return LBool::UNKNOWN;
}

void OptContext::display_assignment(std::ostream& out) const {
    out << "(objectives\n";
    for (const auto& o : objectives_) {
        std::string label;
        if (o.kind == ObjKind::MaxSmt) {
            label = o.soft_id.empty() ? "soft" : o.soft_id;
        } else {
            label = print_term::format_term(o.term, false);
        }
        if (o.lower == o.upper) {
            out << " (" << label << " " << o.lower.format_smt2() << ")\n";
        } else {
            out << " (" << label << " (interval " << o.lower.format_smt2()
                << " " << o.upper.format_smt2() << "))\n";
        }
    }
    out << ")\n";
}

std::string OptContext::to_string() const {
    std::ostringstream os;
    if (!params_.logic.empty()) {
        os << "(set-logic " << params_.logic << ")\n";
    }
    std::vector<SortSymbol*> dt_sorts;
    for (const auto& e : th_.declared_sorts()) {
        if (e.value->is_internal()) continue;
        if (e.value->is_datatype()) {
            dt_sorts.push_back(e.value);
        } else {
            os << "(declare-sort " << print_term::quote_identifier(e.key) << " " << e.value->num_params() << ")\n";
        }
    }
    if (!dt_sorts.empty()) {
        os << "(declare-datatypes (";
        for (size_t i = 0; i < dt_sorts.size(); ++i) {
            if (i > 0) os << " ";
            os << "(" << print_term::quote_identifier(dt_sorts[i]->name()) << " "
               << dt_sorts[i]->num_params() << ")";
        }
        os << ") (";
        for (size_t i = 0; i < dt_sorts.size(); ++i) {
            if (i > 0) os << " ";
            SortSymbol* ds = dt_sorts[i];
            const bool has_par = !ds->dt_params().empty();
            if (has_par) {
                os << "(par (";
                for (size_t pi = 0; pi < ds->dt_params().size(); ++pi) {
                    if (pi > 0) os << " ";
                    os << print_term::quote_identifier(ds->dt_params()[pi]->name());
                }
                os << ") ";
            }
            os << "(";
            for (size_t ci = 0; ci < ds->dt_constructors().size(); ++ci) {
                if (ci > 0) os << " ";
                const auto& dc = ds->dt_constructors()[ci];
                os << "(" << print_term::quote_identifier(dc.name);
                for (size_t si = 0; si < dc.selectors.size(); ++si) {
                    os << " (" << print_term::quote_identifier(dc.selectors[si]) << " "
                       << dc.selector_sorts[si]->to_string() << ")";
                }
                os << ")";
            }
            os << ")";
            if (has_par) os << ")";
        }
        os << "))\n";
    }
    for (FunctionSymbol* f : th_.all_declared_funs_order()) {
        if (f->is_intern() || f->is_constructor() || f->is_selector() || f->is_tester()) continue;
        if (f->is_defined() && f->definition()) {
            os << "(define-fun " << print_term::quote_identifier(f->name()) << " (";
            auto dvars = f->definition_vars();
            for (size_t i = 0; i < dvars.size(); ++i) {
                if (i > 0) os << " ";
                os << "(" << print_term::quote_identifier(dvars[i]->name()) << " "
                   << dvars[i]->sort()->to_string() << ")";
            }
            os << ") " << f->return_sort()->to_string() << " "
               << print_term::format_term(f->definition(), false) << ")\n";
            continue;
        }
        if (!f->is_uninterpreted()) continue;
        os << "(declare-fun " << print_term::quote_identifier(f->name()) << " (";
        for (size_t i = 0; i < f->num_params(); ++i) {
            if (i > 0) os << " ";
            os << f->param_sorts()[i]->to_string();
        }
        os << ") " << f->return_sort()->to_string() << ")\n";
    }
    for (size_t i = 0; i < hard_.size(); ++i) {
        if (i < hard_is_tracked_.size() && hard_is_tracked_[i]) continue;
        os << "(assert " << print_term::format_term(hard_[i], false) << ")\n";
    }
    for (const auto& [tf, tl] : tracked_) {
        os << "(assert (=> " << print_term::format_term(tl, false) << " "
           << print_term::format_term(tf, false) << "))\n";
    }
    for (const auto& o : objectives_) {
        if (o.kind == ObjKind::MaxSmt) {
            if (o.softs.empty()) {
                os << "(assert-soft true :weight 0";
                if (!o.soft_id.empty()) os << " :id " << print_term::quote_identifier(o.soft_id);
                os << ")\n";
            }
            for (const auto& sc : o.softs) {
                os << "(assert-soft " << print_term::format_term(sc.formula, false) << " :weight ";
                if (sc.weight.is_integral()) {
                    os << sc.weight.numerator().to_string();
                } else {
                    os << "(/ " << sc.weight.numerator().to_string() << " "
                       << sc.weight.denominator().to_string() << ")";
                }
                if (!o.soft_id.empty()) os << " :id " << print_term::quote_identifier(o.soft_id);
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
        if (pb::is_pb_op(nm)) {
            std::vector<uint8_t> bvals;
            bvals.reserve(app->num_params());
            bool all_bool = true;
            for (Term* p : app->parameters()) {
                Term* v = eval(p);
                if (v == th_.true_term()) bvals.push_back(1);
                else if (v == th_.false_term()) bvals.push_back(0);
                else { all_bool = false; break; }
            }
            if (all_bool) {
                return pb::eval_pb(nm, fn->indices(), bvals) ? th_.true_term() : th_.false_term();
            }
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
        if (Term* ffr = ModelBuilder::eval_ff_app(th_, app, eval)) return ffr;
        if (Term* strr = ModelBuilder::eval_string_app(th_, app, eval)) return strr;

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
        std::function<std::optional<bool>(Term*, Term*)> vals_eq_opt = [&](Term* a, Term* b) -> std::optional<bool> {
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
            if (a->is_application() && b->is_application()) {
                auto* aa = a->as_app();
                auto* ba = b->as_app();
                if (aa->num_params() == 0 && ba->num_params() == 0 &&
                    aa->function()->is_model_value() && ba->function()->is_model_value() &&
                    a->sort()->real_sort()->equals_sort(b->sort()->real_sort())) {
                    return a == b;
                }
                if (aa->function()->is_constructor() && ba->function()->is_constructor()) {
                    if (aa->function() != ba->function() || aa->num_params() != ba->num_params()) {
                        return false;
                    }
                    bool any_unk = false;
                    for (size_t k = 0; k < aa->num_params(); ++k) {
                        auto eq = vals_eq_opt(aa->param(k), ba->param(k));
                        if (eq.has_value() && !*eq) return false;
                        if (!eq.has_value()) any_unk = true;
                    }
                    if (!any_unk) return true;
                }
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
            auto lookup_div0 = [&](std::string_view op_name, const Rational& dividend) -> Term* {
                for (const auto& e : model_.div_zero_interps) {
                    if (e.op == op_name && e.dividend == dividend && e.value) return e.value;
                }
                return nullptr;
            };
            if (nm == smtlib::DIVIDE && args.size() >= 2) {
                bool zero_div = false;
                Rational acc = get_r(args[0]);
                for (size_t i = 1; i < args.size(); ++i) {
                    Rational d = get_r(args[i]);
                    if (d.is_zero()) {
                        if (Term* dz = lookup_div0(smtlib::DIVIDE, acc)) {
                            acc = dz->is_constant() ? dz->as_const()->rational() : acc;
                            if (!dz->is_constant()) { zero_div = true; break; }
                        } else {
                            zero_div = true;
                            break;
                        }
                    } else {
                        acc = acc.div(d);
                    }
                }
                if (!zero_div) return th_.constant(acc, rs);
            }
            if (nm == smtlib::DIV && args.size() == 2 &&
                get_r(args[0]).is_integral() && get_r(args[1]).is_integral()) {
                Rational d = get_r(args[1]);
                if (d.is_zero()) {
                    if (Term* dz = lookup_div0(smtlib::DIV, get_r(args[0]))) return dz;
                } else {
                    Rational q = get_r(args[0]).div(d);
                    return th_.constant(d.signum() > 0 ? q.floor() : q.ceil(), th_.int_sort());
                }
            }
            if (nm == smtlib::MOD && args.size() == 2 &&
                get_r(args[0]).is_integral() && get_r(args[1]).is_integral()) {
                Rational a = get_r(args[0]);
                Rational d = get_r(args[1]);
                if (d.is_zero()) {
                    if (Term* dz = lookup_div0(smtlib::MOD, a)) return dz;
                } else {
                    Rational q = a.div(d);
                    Rational qi = d.signum() > 0 ? q.floor() : q.ceil();
                    return th_.constant(a.sub(d.mul(qi)), th_.int_sort());
                }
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
    box_active_ = src.box_active_;
    box_index_ = src.box_index_;
    box_models_ = src.box_models_;
    box_statuses_ = src.box_statuses_;
    box_assumps_ = src.box_assumps_;
    pareto_active_ = src.pareto_active_;
    pareto1_done_ = src.pareto1_done_;
    pareto_points_ = src.pareto_points_;
    pareto_assumps_ = src.pareto_assumps_;
    pareto_epoch_ = src.pareto_epoch_;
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
    hard_is_tracked_ = src.hard_is_tracked_;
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
    pareto1_done_ = src.pareto1_done_;
    pareto_points_ = src.pareto_points_;
    pareto_assumps_.clear();
    for (Term* a : src.pareto_assumps_) pareto_assumps_.push_back(tr_term(a));
    pareto_epoch_ = src.pareto_epoch_;
    hard_cache_ = {};
    hard_cache_marks_.clear();

    auto tr_snapshot = [&](const OptModelSnapshot& s) {
        OptModelSnapshot dst;
        dst.available = s.available;
        dst.model_string = s.model_string;
        for (const auto& [f, v] : s.const_interps) {
            dst.const_interps.emplace_back(tr_fun(f), tr_term(v));
        }
        for (const auto& fi : s.func_interps) {
            ModelBuilder::FuncInterpData nfi;
            nfi.fun = tr_fun(fi.fun);
            nfi.else_val = tr_term(fi.else_val);
            for (const auto& e : fi.entries) {
                ModelBuilder::FunEntry ne;
                for (Term* a : e.args) ne.args.push_back(tr_term(a));
                ne.ret = tr_term(e.ret);
                nfi.entries.push_back(std::move(ne));
            }
            dst.func_interps.push_back(std::move(nfi));
        }
        for (const auto& [so, u] : s.sort_universes) {
            std::vector<Term*> nu;
            for (Term* t : u) nu.push_back(tr_term(t));
            dst.sort_universes.emplace_back(tr_sort(so), std::move(nu));
        }
        for (const auto& e : s.div_zero_interps) {
            dst.div_zero_interps.push_back({e.op, e.dividend, e.value ? tr_term(e.value) : nullptr});
        }
        dst.fp_partial_interps = s.fp_partial_interps;
        return dst;
    };

    model_ = tr_snapshot(src.model_);
    box_active_ = src.box_active_;
    box_index_ = src.box_index_;
    box_statuses_ = src.box_statuses_;
    box_models_.clear();
    box_models_.reserve(src.box_models_.size());
    for (const auto& bm : src.box_models_) {
        box_models_.push_back(tr_snapshot(bm));
    }
    box_assumps_.clear();
    for (Term* a : src.box_assumps_) box_assumps_.push_back(tr_term(a));
}

} // namespace helix::opt
