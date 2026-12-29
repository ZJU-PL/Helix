#include "induct/induct_analyze.hpp"

#include "induct/induct_internal.hpp"
#include "logic/function_symbol.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"

#include <algorithm>
#include <array>
#include <cstdint>
#include <limits>

namespace helix::induct {

using detail::extract_int_const;
using detail::tester_ctor_name_local;
using detail::unwrap_annot;

// ============================================================================
// GroundQuickChecker
// ============================================================================
bool GroundQuickChecker::QcVal::operator==(const QcVal& o) const noexcept {
    if (kind != o.kind) return false;
    switch (kind) {
        case Kind::Bool: return bval == o.bval;
        case Kind::Int: return ival == o.ival;
        case Kind::Uninterp:
            return uval == o.uval && (sort == o.sort || (sort && o.sort && sort->equals_sort(o.sort)));
        case Kind::Ctor:
            return ctor == o.ctor && args == o.args;
    }
    return false;
}

namespace {

size_t hash_qc_val(const GroundQuickChecker::QcVal& v) noexcept {
    size_t h = static_cast<size_t>(v.kind) * 1469598103934665603ULL;
    switch (v.kind) {
        case GroundQuickChecker::QcVal::Kind::Bool:
            h ^= (v.bval ? 0x9e3779b97f4a7c15ULL : 0x517cc1b727220a95ULL);
            break;
        case GroundQuickChecker::QcVal::Kind::Int:
            h ^= std::hash<int64_t>{}(v.ival) + 0x9e3779b97f4a7c15ULL;
            break;
        case GroundQuickChecker::QcVal::Kind::Uninterp:
            h ^= (static_cast<size_t>(v.uval) * 0x9e3779b97f4a7c15ULL) ^
                 (v.sort ? static_cast<size_t>(v.sort->real_sort()->id()) : 0ULL);
            break;
        case GroundQuickChecker::QcVal::Kind::Ctor:
            h ^= std::hash<const void*>{}(v.ctor);
            for (const auto& a : v.args) {
                h ^= hash_qc_val(a) + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
            }
            break;
    }
    return h;
}

bool is_valid_qc_pattern(Term* pat,
                         const std::unordered_set<TermVariable*>& qset,
                         std::unordered_set<TermVariable*>& bound_out,
                         int& specificity_out) {
    pat = unwrap_annot(pat);
    if (!pat) return false;
    if (pat->is_variable()) {
        TermVariable* tv = pat->as_var();
        if (!qset.count(tv)) return false;
        bound_out.insert(tv);
        return true;
    }
    int64_t cval = 0;
    if (extract_int_const(pat, cval)) {
        specificity_out += 20;
        return true;
    }
    if (pat->is_application()) {
        auto* app = pat->as_app();
        FunctionSymbol* fn = app->function();
        if (fn->is_constructor()) {
            specificity_out += 12;
            for (Term* p : app->parameters()) {
                if (!is_valid_qc_pattern(p, qset, bound_out, specificity_out)) return false;
            }
            return true;
        }
        // `(+ v c)` or `(+ c v)` or `(- v c)` with small constant c.
        if ((fn->name() == smtlib::PLUS || fn->name() == smtlib::MINUS) && app->num_params() == 2) {
            Term* a = unwrap_annot(app->parameters()[0]);
            Term* b = unwrap_annot(app->parameters()[1]);
            int64_t k = 0;
            if (a->is_variable() && qset.count(a->as_var()) && extract_int_const(b, k) && k >= -16 && k <= 16) {
                bound_out.insert(a->as_var());
                specificity_out += 10;
                return true;
            }
            if (fn->name() == smtlib::PLUS && b->is_variable() && qset.count(b->as_var()) &&
                extract_int_const(a, k) && k >= -16 && k <= 16) {
                bound_out.insert(b->as_var());
                specificity_out += 10;
                return true;
            }
        }
    }
    return false;
}

bool rhs_looks_like_defining_body(const Term* rhs, const FunctionSymbol* fn) {
    if (!rhs) return false;
    rhs = unwrap_annot(const_cast<Term*>(rhs));
    if (rhs->is_match() || rhs->is_constant() || rhs->is_variable()) return true;
    if (rhs->is_application()) {
        const auto* app = rhs->as_app();
        if (app->function() == fn) return false; // Avoid `f(x, y) = f(y, x)` commutativity loops!
        return true;
    }
    return false;
}

} // namespace

size_t GroundQuickChecker::MemoKeyHash::operator()(const MemoKey& k) const noexcept {
    size_t h = std::hash<const void*>{}(k.fn);
    for (const auto& a : k.args) {
        h ^= hash_qc_val(a) + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
    }
    return h;
}

GroundQuickChecker::GroundQuickChecker(Theory& th,
                                       std::span<const RecFunDef> rec_defs,
                                       std::span<Term* const> axioms)
    : th_(th) {
    for (const RecFunDef& def : rec_defs) {
        if (!def.fn || !def.body) continue;
        rec_def_funs_.insert(def.fn);
        QcRule r;
        r.arg_pats.assign(def.params.begin(), def.params.end());
        r.rhs = formula_unlet(strip_annotations(def.body));
        r.pat_vars.insert(def.params.begin(), def.params.end());
        r.specificity = 100;
        rules_[def.fn].push_back(std::move(r));
    }
    for (Term* ax : axioms) {
        add_rules_from_axiom(ax);
    }
    for (auto& [_, rlist] : rules_) {
        std::stable_sort(rlist.begin(), rlist.end(), [](const QcRule& a, const QcRule& b) {
            return a.specificity > b.specificity;
        });
    }
}

void GroundQuickChecker::add_rules_from_axiom(Term* ax) {
    if (!ax) return;
    Term* cur = unwrap_annot(formula_unlet(strip_annotations(ax)));
    if (!cur) return;

    std::unordered_set<TermVariable*> qset;
    while (cur && cur->is_quantified() && cur->as_quant()->is_forall()) {
        for (TermVariable* v : cur->as_quant()->variables()) qset.insert(v);
        cur = unwrap_annot(cur->as_quant()->subformula());
    }
    if (!cur || !cur->is_application()) return;

    Term* guard = nullptr;
    if (cur->as_app()->function()->name() == smtlib::IMPLIES && cur->as_app()->num_params() == 2) {
        guard = unwrap_annot(cur->as_app()->parameters()[0]);
        if (term_contains_quantifier(guard)) return;
        cur = unwrap_annot(cur->as_app()->parameters()[1]);
        if (!cur || !cur->is_application()) return;
    }

    auto try_register = [&](Term* lhs, Term* rhs) {
        lhs = unwrap_annot(lhs);
        rhs = unwrap_annot(rhs);
        if (!lhs || !rhs || !lhs->is_application()) return;
        if (term_contains_quantifier(rhs)) return;
        auto* lapp = lhs->as_app();
        FunctionSymbol* fn = lapp->function();
        if (!fn->is_uninterpreted() || fn->is_constructor() || fn->is_selector() ||
            fn->is_tester() || fn->is_defined()) {
            return;
        }
        if (rec_def_funs_.count(fn)) return; // Already has exact `define-fun-rec` body!
        if (lapp->num_params() == 0 || lapp->num_params() > 6) return;

        std::unordered_set<TermVariable*> bound_vars;
        int spec = 0;
        std::vector<Term*> pats;
        pats.reserve(lapp->num_params());
        for (Term* p : lapp->parameters()) {
            if (!is_valid_qc_pattern(p, qset, bound_vars, spec)) return;
            pats.push_back(unwrap_annot(p));
        }

        // Reject all-variable rules whose RHS does not look like a definition (e.g. `f(x,y) = f(y,x)`).
        if (spec == 0) {
            if (!rhs_looks_like_defining_body(rhs, fn)) return;
            if (guard) spec = 6;
            else spec = 3;
        } else if (guard) {
            spec += 1;
        }

        // Every free variable of `rhs` and `guard` must be bound by `lhs`.
        compute_free_vars(rhs);
        for (TermVariable* fv : rhs->free_vars()) {
            if (!bound_vars.count(fv)) return;
        }
        if (guard) {
            compute_free_vars(guard);
            for (TermVariable* fv : guard->free_vars()) {
                if (!bound_vars.count(fv)) return;
            }
        }

        QcRule r;
        r.arg_pats = std::move(pats);
        r.guard = guard;
        r.rhs = rhs;
        r.pat_vars = std::move(bound_vars);
        r.specificity = spec;
        rules_[fn].push_back(std::move(r));
    };

    auto* app = cur->as_app();
    const std::string_view nm = app->function()->name();
    if (nm == smtlib::AND) {
        for (Term* p : app->parameters()) {
            Term* sp = unwrap_annot(p);
            if (!sp || !sp->is_application()) continue;
            if (sp->as_app()->function()->name() == smtlib::EQUALS && sp->as_app()->num_params() == 2) {
                try_register(sp->as_app()->parameters()[0], sp->as_app()->parameters()[1]);
                try_register(sp->as_app()->parameters()[1], sp->as_app()->parameters()[0]);
            }
        }
    } else if (nm == smtlib::EQUALS && app->num_params() == 2) {
        try_register(app->parameters()[0], app->parameters()[1]);
        try_register(app->parameters()[1], app->parameters()[0]);
    } else if (nm == smtlib::NOT && app->num_params() == 1) {
        try_register(app->parameters()[0], th_.false_term());
    } else if (app->function()->is_uninterpreted() && app->sort()->is_bool_sort()) {
        try_register(cur, th_.true_term());
    }
}

bool GroundQuickChecker::match_pattern(Term* pat, const QcVal& val,
                                       const std::unordered_set<TermVariable*>& pat_vars,
                                       std::unordered_map<const TermVariable*, QcVal>& env) const {
    pat = unwrap_annot(pat);
    if (!pat) return false;
    if (pat->is_variable()) {
        TermVariable* tv = pat->as_var();
        if (!pat_vars.count(tv)) return false;
        auto it = env.find(tv);
        if (it != env.end()) return it->second == val;
        env.emplace(tv, val);
        return true;
    }
    int64_t cval = 0;
    if (extract_int_const(pat, cval)) {
        return val.kind == QcVal::Kind::Int && val.ival == cval;
    }
    if (pat->is_application()) {
        auto* app = pat->as_app();
        FunctionSymbol* fn = app->function();
        if (fn->is_constructor()) {
            if (val.kind != QcVal::Kind::Ctor || val.ctor != fn ||
                val.args.size() != app->num_params()) {
                return false;
            }
            for (size_t i = 0; i < app->num_params(); ++i) {
                if (!match_pattern(app->parameters()[i], val.args[i], pat_vars, env)) return false;
            }
            return true;
        }
        if ((fn->name() == smtlib::PLUS || fn->name() == smtlib::MINUS) && app->num_params() == 2 &&
            val.kind == QcVal::Kind::Int) {
            Term* a = unwrap_annot(app->parameters()[0]);
            Term* b = unwrap_annot(app->parameters()[1]);
            int64_t k = 0;
            TermVariable* tv = nullptr;
            int64_t target_v = 0;
            if (a->is_variable() && extract_int_const(b, k)) {
                tv = a->as_var();
                __int128 tmp = (fn->name() == smtlib::PLUS)
                                   ? (static_cast<__int128>(val.ival) - static_cast<__int128>(k))
                                   : (static_cast<__int128>(val.ival) + static_cast<__int128>(k));
                if (tmp < INT64_MIN || tmp > INT64_MAX) return false;
                target_v = static_cast<int64_t>(tmp);
            } else if (fn->name() == smtlib::PLUS && b->is_variable() && extract_int_const(a, k)) {
                tv = b->as_var();
                __int128 tmp = static_cast<__int128>(val.ival) - static_cast<__int128>(k);
                if (tmp < INT64_MIN || tmp > INT64_MAX) return false;
                target_v = static_cast<int64_t>(tmp);
            }
            if (tv && pat_vars.count(tv)) {
                QcVal iv;
                iv.kind = QcVal::Kind::Int;
                iv.ival = target_v;
                iv.sort = th_.int_sort();
                auto it = env.find(tv);
                if (it != env.end()) return it->second == iv;
                env.emplace(tv, std::move(iv));
                return true;
            }
        }
    }
    return false;
}

std::optional<GroundQuickChecker::QcVal> GroundQuickChecker::eval_term(
    Term* t,
    std::unordered_map<const TermVariable*, QcVal>& env,
    int& fuel,
    int depth) {
    if (!t || fuel <= 0 || depth > 28) return std::nullopt;
    --fuel;
    t = unwrap_annot(t);
    if (!t) return std::nullopt;

    auto mk_bool = [&](bool b) {
        QcVal v;
        v.kind = QcVal::Kind::Bool;
        v.bval = b;
        v.sort = th_.bool_sort();
        return v;
    };
    auto mk_int = [&](int64_t x) {
        QcVal v;
        v.kind = QcVal::Kind::Int;
        v.ival = x;
        v.sort = th_.int_sort();
        return v;
    };

    switch (t->kind()) {
        case TermKind::Constant: {
            int64_t cv = 0;
            if (extract_int_const(t, cv)) return mk_int(cv);
            return std::nullopt;
        }
        case TermKind::Variable: {
            auto it = env.find(t->as_var());
            if (it != env.end()) return it->second;
            return std::nullopt;
        }
        case TermKind::Annotated:
            return eval_term(t->as_annot()->subterm(), env, fuel, depth);
        case TermKind::Let: {
            const auto* lt = t->as_let();
            std::vector<QcVal> vals;
            vals.reserve(lt->values().size());
            for (Term* v : lt->values()) {
                auto ev = eval_term(v, env, fuel, depth);
                if (!ev) return std::nullopt;
                vals.push_back(std::move(*ev));
            }
            std::vector<std::pair<const TermVariable*, std::optional<QcVal>>> saved;
            for (size_t i = 0; i < lt->variables().size(); ++i) {
                const TermVariable* tv = lt->variables()[i];
                auto it = env.find(tv);
                if (it != env.end()) saved.emplace_back(tv, it->second);
                else saved.emplace_back(tv, std::nullopt);
                env[tv] = vals[i];
            }
            auto res = eval_term(lt->subterm(), env, fuel, depth);
            for (auto& [tv, old] : saved) {
                if (old) env[tv] = std::move(*old);
                else env.erase(tv);
            }
            return res;
        }
        case TermKind::Match: {
            const auto* m = t->as_match();
            auto dv = eval_term(m->data_term(), env, fuel, depth);
            if (!dv || dv->kind != QcVal::Kind::Ctor) return std::nullopt;
            for (const auto& mc : m->cases()) {
                if (mc.constructor == dv->ctor && mc.vars.size() == dv->args.size()) {
                    std::vector<std::pair<const TermVariable*, std::optional<QcVal>>> saved;
                    for (size_t i = 0; i < mc.vars.size(); ++i) {
                        const TermVariable* tv = mc.vars[i];
                        auto it = env.find(tv);
                        if (it != env.end()) saved.emplace_back(tv, it->second);
                        else saved.emplace_back(tv, std::nullopt);
                        env[tv] = dv->args[i];
                    }
                    auto res = eval_term(mc.body, env, fuel, depth);
                    for (auto& [tv, old] : saved) {
                        if (old) env[tv] = std::move(*old);
                        else env.erase(tv);
                    }
                    return res;
                }
                if (mc.constructor == nullptr) {
                    if (mc.vars.size() == 1) {
                        const TermVariable* tv = mc.vars[0];
                        auto it = env.find(tv);
                        std::optional<QcVal> old = (it != env.end()) ? std::optional<QcVal>(it->second) : std::nullopt;
                        env[tv] = *dv;
                        auto res = eval_term(mc.body, env, fuel, depth);
                        if (old) env[tv] = std::move(*old);
                        else env.erase(tv);
                        return res;
                    }
                    if (mc.vars.empty()) return eval_term(mc.body, env, fuel, depth);
                }
            }
            return std::nullopt;
        }
        case TermKind::Quantified:
        case TermKind::Lambda:
            return std::nullopt;
        case TermKind::Application: {
            auto* app = t->as_app();
            FunctionSymbol* fn = app->function();
            const std::string_view nm = fn->name();

            if (t == th_.true_term() || nm == smtlib::TRUE_SYM) return mk_bool(true);
            if (t == th_.false_term() || nm == smtlib::FALSE_SYM) return mk_bool(false);

            if (nm == smtlib::NOT && app->num_params() == 1) {
                auto a = eval_term(app->parameters()[0], env, fuel, depth);
                if (!a || a->kind != QcVal::Kind::Bool) return std::nullopt;
                return mk_bool(!a->bval);
            }
            if (nm == smtlib::AND) {
                bool saw_unk = false;
                for (Term* p : app->parameters()) {
                    auto a = eval_term(p, env, fuel, depth);
                    if (!a || a->kind != QcVal::Kind::Bool) { saw_unk = true; continue; }
                    if (!a->bval) return mk_bool(false);
                }
                return saw_unk ? std::nullopt : std::optional<QcVal>(mk_bool(true));
            }
            if (nm == smtlib::OR) {
                bool saw_unk = false;
                for (Term* p : app->parameters()) {
                    auto a = eval_term(p, env, fuel, depth);
                    if (!a || a->kind != QcVal::Kind::Bool) { saw_unk = true; continue; }
                    if (a->bval) return mk_bool(true);
                }
                return saw_unk ? std::nullopt : std::optional<QcVal>(mk_bool(false));
            }
            if (nm == smtlib::IMPLIES && app->num_params() == 2) {
                auto a = eval_term(app->parameters()[0], env, fuel, depth);
                if (a && a->kind == QcVal::Kind::Bool && !a->bval) return mk_bool(true);
                auto b = eval_term(app->parameters()[1], env, fuel, depth);
                if (b && b->kind == QcVal::Kind::Bool && b->bval) return mk_bool(true);
                if (a && b && a->kind == QcVal::Kind::Bool && b->kind == QcVal::Kind::Bool) {
                    return mk_bool(!a->bval || b->bval);
                }
                return std::nullopt;
            }
            if (nm == smtlib::XOR && app->num_params() == 2) {
                auto a = eval_term(app->parameters()[0], env, fuel, depth);
                auto b = eval_term(app->parameters()[1], env, fuel, depth);
                if (!a || !b || a->kind != QcVal::Kind::Bool || b->kind != QcVal::Kind::Bool) return std::nullopt;
                return mk_bool(a->bval != b->bval);
            }
            if (nm == smtlib::ITE && app->num_params() == 3) {
                auto c = eval_term(app->parameters()[0], env, fuel, depth);
                if (!c || c->kind != QcVal::Kind::Bool) return std::nullopt;
                return eval_term(c->bval ? app->parameters()[1] : app->parameters()[2], env, fuel, depth);
            }
            if (nm == smtlib::EQUALS && app->num_params() >= 2) {
                auto first = eval_term(app->parameters()[0], env, fuel, depth);
                if (!first) return std::nullopt;
                for (size_t i = 1; i < app->num_params(); ++i) {
                    auto nxt = eval_term(app->parameters()[i], env, fuel, depth);
                    if (!nxt) return std::nullopt;
                    if (!(*first == *nxt)) return mk_bool(false);
                }
                return mk_bool(true);
            }
            if (nm == smtlib::DISTINCT && app->num_params() >= 2) {
                std::vector<QcVal> vals;
                vals.reserve(app->num_params());
                for (Term* p : app->parameters()) {
                    auto ev = eval_term(p, env, fuel, depth);
                    if (!ev) return std::nullopt;
                    for (const auto& prev : vals) {
                        if (prev == *ev) return mk_bool(false);
                    }
                    vals.push_back(std::move(*ev));
                }
                return mk_bool(true);
            }

            // Integer arithmetic
            if (nm == smtlib::PLUS || nm == smtlib::MINUS || nm == smtlib::MUL ||
                nm == smtlib::DIV || nm == smtlib::MOD || nm == smtlib::ABS ||
                nm == smtlib::LT || nm == smtlib::LEQ || nm == smtlib::GT || nm == smtlib::GEQ) {
                std::vector<int64_t> ivs;
                ivs.reserve(app->num_params());
                for (Term* p : app->parameters()) {
                    auto ev = eval_term(p, env, fuel, depth);
                    if (!ev || ev->kind != QcVal::Kind::Int) return std::nullopt;
                    ivs.push_back(ev->ival);
                }
                if (nm == smtlib::PLUS) {
                    __int128 acc = 0;
                    for (int64_t x : ivs) acc += x;
                    if (acc < INT64_MIN || acc > INT64_MAX) return std::nullopt;
                    return mk_int(static_cast<int64_t>(acc));
                }
                if (nm == smtlib::MINUS) {
                    if (ivs.size() == 1) {
                        if (ivs[0] == INT64_MIN) return std::nullopt;
                        return mk_int(-ivs[0]);
                    }
                    __int128 acc = ivs[0];
                    for (size_t i = 1; i < ivs.size(); ++i) acc -= ivs[i];
                    if (acc < INT64_MIN || acc > INT64_MAX) return std::nullopt;
                    return mk_int(static_cast<int64_t>(acc));
                }
                if (nm == smtlib::MUL) {
                    __int128 acc = 1;
                    for (int64_t x : ivs) {
                        acc *= x;
                        if (acc < INT64_MIN || acc > INT64_MAX) return std::nullopt;
                    }
                    return mk_int(static_cast<int64_t>(acc));
                }
                if (nm == smtlib::ABS && ivs.size() == 1) {
                    if (ivs[0] == INT64_MIN) return std::nullopt;
                    return mk_int(ivs[0] < 0 ? -ivs[0] : ivs[0]);
                }
                if ((nm == smtlib::DIV || nm == smtlib::MOD) && ivs.size() == 2) {
                    const int64_t a = ivs[0];
                    const int64_t b = ivs[1];
                    if (b == 0 || (a == INT64_MIN && b == -1)) return std::nullopt;
                    // SMT-LIB Euclidean div/mod: a = b*q + r with 0 <= r < |b|.
                    int64_t q = a / b;
                    int64_t r = a % b;
                    if (r < 0) {
                        if (b > 0) { --q; r += b; }
                        else { ++q; r -= b; }
                    }
                    return mk_int(nm == smtlib::DIV ? q : r);
                }
                if (ivs.size() >= 2) {
                    for (size_t i = 0; i + 1 < ivs.size(); ++i) {
                        bool ok = false;
                        if (nm == smtlib::LT) ok = ivs[i] < ivs[i + 1];
                        else if (nm == smtlib::LEQ) ok = ivs[i] <= ivs[i + 1];
                        else if (nm == smtlib::GT) ok = ivs[i] > ivs[i + 1];
                        else if (nm == smtlib::GEQ) ok = ivs[i] >= ivs[i + 1];
                        if (!ok) return mk_bool(false);
                    }
                    return mk_bool(true);
                }
                return std::nullopt;
            }

            // Datatype constructors / testers / selectors
            if (fn->is_constructor()) {
                QcVal v;
                v.kind = QcVal::Kind::Ctor;
                v.ctor = fn;
                v.sort = t->sort()->real_sort();
                v.args.reserve(app->num_params());
                for (Term* p : app->parameters()) {
                    auto ev = eval_term(p, env, fuel, depth);
                    if (!ev) return std::nullopt;
                    v.args.push_back(std::move(*ev));
                }
                return v;
            }
            if (fn->is_tester() && app->num_params() == 1) {
                auto ev = eval_term(app->parameters()[0], env, fuel, depth);
                if (!ev || ev->kind != QcVal::Kind::Ctor) return std::nullopt;
                std::string_view expected = tester_ctor_name_local(fn);
                if (expected.empty()) return std::nullopt;
                return mk_bool(ev->ctor->name() == expected);
            }
            if (fn->is_selector() && app->num_params() == 1) {
                auto ev = eval_term(app->parameters()[0], env, fuel, depth);
                if (!ev || ev->kind != QcVal::Kind::Ctor || !ev->sort || !ev->sort->is_datatype_sort()) {
                    return std::nullopt;
                }
                for (const auto& c : ev->sort->symbol()->dt_constructors()) {
                    if (c.name == ev->ctor->name()) {
                        for (size_t si = 0; si < c.selectors.size(); ++si) {
                            if (c.selectors[si] == fn->name() && si < ev->args.size()) {
                                return ev->args[si];
                            }
                        }
                    }
                }
                return std::nullopt;
            }

            // Defined / axiom-rewritten user function
            auto rit = rules_.find(fn);
            if (rit == rules_.end()) return std::nullopt;

            std::vector<QcVal> arg_vals;
            arg_vals.reserve(app->num_params());
            for (Term* p : app->parameters()) {
                auto ev = eval_term(p, env, fuel, depth);
                if (!ev) return std::nullopt;
                arg_vals.push_back(std::move(*ev));
            }

            MemoKey mk{fn, arg_vals};
            if (auto mit = eval_memo_.find(mk); mit != eval_memo_.end()) {
                return mit->second;
            }

            // Reserve sentinel to prevent infinite self-recursion loops.
            std::optional<QcVal> result = std::nullopt;
            for (const QcRule& rule : rit->second) {
                if (rule.arg_pats.size() != arg_vals.size()) continue;
                std::unordered_map<const TermVariable*, QcVal> local_env;
                bool matched = true;
                for (size_t i = 0; i < arg_vals.size(); ++i) {
                    if (!match_pattern(rule.arg_pats[i], arg_vals[i], rule.pat_vars, local_env)) {
                        matched = false;
                        break;
                    }
                }
                if (!matched) continue;
                if (rule.guard) {
                    auto gv = eval_term(rule.guard, local_env, fuel, depth + 1);
                    if (!gv || gv->kind != QcVal::Kind::Bool || !gv->bval) continue;
                }
                auto rv = eval_term(rule.rhs, local_env, fuel, depth + 1);
                if (rv) {
                    result = std::move(rv);
                    break;
                }
            }
            // Only cache definite results (don't cache fuel exhaustion!).
            if (result && eval_memo_.size() < 2048) {
                eval_memo_.emplace(std::move(mk), result);
            }
            return result;
        }
    }
    return std::nullopt;
}

const std::vector<GroundQuickChecker::QcVal>& GroundQuickChecker::get_test_values(Sort* s) {
    Sort* rs = s->real_sort();
    if (auto it = test_val_cache_.find(rs); it != test_val_cache_.end()) return it->second;
    auto vals = build_test_values(rs, /*depth=*/0);
    auto [it, _] = test_val_cache_.emplace(rs, std::move(vals));
    return it->second;
}

std::vector<GroundQuickChecker::QcVal> GroundQuickChecker::build_test_values(Sort* s, uint32_t depth) {
    Sort* rs = s->real_sort();
    std::vector<QcVal> out;
    if (rs->is_bool_sort()) {
        QcVal f; f.kind = QcVal::Kind::Bool; f.bval = false; f.sort = rs;
        QcVal t; t.kind = QcVal::Kind::Bool; t.bval = true; t.sort = rs;
        out.push_back(f);
        out.push_back(t);
        return out;
    }
    if (rs->is_int_sort()) {
        const int64_t lim = (depth == 0) ? 3 : 2;
        for (int64_t x = 0; x < lim; ++x) {
            QcVal v; v.kind = QcVal::Kind::Int; v.ival = x; v.sort = rs;
            out.push_back(v);
        }
        return out;
    }
    if (!rs->is_datatype_sort()) {
        // Canonical distinct elements e0, e1 for uninterpreted element sorts (e.g. List of Elem).
        for (uint32_t u = 0; u < 2; ++u) {
            QcVal v; v.kind = QcVal::Kind::Uninterp; v.uval = u; v.sort = rs;
            out.push_back(v);
        }
        return out;
    }

    SortSymbol* sym = rs->symbol();
    auto dt_args = rs->args();
    const auto& ctors = sym->dt_constructors();
    if (ctors.empty() || ctors.size() > 8) return out;

    const size_t cap = (depth == 0) ? 4 : 2;
    auto push_unique = [&](QcVal v) {
        if (out.size() >= cap) return;
        for (const auto& ex : out) {
            if (ex == v) return;
        }
        out.push_back(std::move(v));
    };

    // 1. Base (non-self-recursive) constructors.
    std::vector<size_t> rec_ctors;
    for (size_t ci = 0; ci < ctors.size(); ++ci) {
        bool self_rec = false;
        for (Sort* ss : ctors[ci].selector_sorts) {
            Sort* inst = (sym->num_params() > 0) ? ss->map_sort(dt_args)->real_sort() : ss->real_sort();
            if (inst->equals_sort(rs)) { self_rec = true; break; }
        }
        if (self_rec) {
            rec_ctors.push_back(ci);
            continue;
        }
        FunctionSymbol* cfn = th_.instantiate_dt_constructor(sym, ci, dt_args);
        if (ctors[ci].selector_sorts.empty()) {
            QcVal v; v.kind = QcVal::Kind::Ctor; v.ctor = cfn; v.sort = rs;
            push_unique(std::move(v));
        } else if (depth < 2) {
            std::vector<std::vector<QcVal>> arg_choices;
            bool ok = true;
            for (Sort* ss : ctors[ci].selector_sorts) {
                Sort* inst = (sym->num_params() > 0) ? ss->map_sort(dt_args)->real_sort() : ss->real_sort();
                auto cv = build_test_values(inst, depth + 1);
                if (cv.empty()) { ok = false; break; }
                arg_choices.push_back(std::move(cv));
            }
            if (ok) {
                // Emit up to 2 distinct base instances (e.g. leaf(0), leaf(1)).
                for (size_t k = 0; k < 2 && out.size() < cap; ++k) {
                    QcVal v; v.kind = QcVal::Kind::Ctor; v.ctor = cfn; v.sort = rs;
                    for (const auto& ch : arg_choices) {
                        v.args.push_back(ch[k % ch.size()]);
                    }
                    push_unique(std::move(v));
                }
            }
        }
    }

    if (out.empty() || rec_ctors.empty() || depth >= 2) return out;

    // 2. Build small depth-1 and depth-2 recursive constructor instances (including asymmetric ones!).
    const QcVal base0 = out[0];
    for (size_t rci : rec_ctors) {
        if (out.size() >= cap) break;
        FunctionSymbol* cfn = th_.instantiate_dt_constructor(sym, rci, dt_args);
        const auto& sels = ctors[rci].selector_sorts;
        std::vector<size_t> self_positions;
        std::vector<std::vector<QcVal>> non_self_vals(sels.size());
        bool ok = true;
        for (size_t si = 0; si < sels.size(); ++si) {
            Sort* inst = (sym->num_params() > 0) ? sels[si]->map_sort(dt_args)->real_sort() : sels[si]->real_sort();
            if (inst->equals_sort(rs)) {
                self_positions.push_back(si);
            } else {
                non_self_vals[si] = build_test_values(inst, depth + 1);
                if (non_self_vals[si].empty()) { ok = false; break; }
            }
        }
        if (!ok) continue;

        auto mk_rec = [&](size_t elem_pick, const std::vector<QcVal>& rec_children) {
            QcVal v; v.kind = QcVal::Kind::Ctor; v.ctor = cfn; v.sort = rs;
            size_t ridx = 0;
            for (size_t si = 0; si < sels.size(); ++si) {
                if (ridx < self_positions.size() && self_positions[ridx] == si) {
                    v.args.push_back(rec_children[ridx++]);
                } else {
                    const auto& nv = non_self_vals[si];
                    v.args.push_back(nv[elem_pick % nv.size()]);
                }
            }
            return v;
        };

        if (self_positions.size() == 1) {
            // Nat-like `S(x)` or List-like `cons(h, t)`:
            // Produce: c(e0, base), c(e1, c(e0, base)), c(e1, base) or S(S(S(Z)))!
            QcVal d1_0 = mk_rec(0, {base0});
            push_unique(d1_0);
            QcVal d2 = mk_rec(1, {d1_0}); // cons(1, cons(0, nil)) or S(S(Z)) — asymmetric!
            push_unique(d2);
            if (sels.size() == 1) {
                // Unary Nat-like: add depth-3 `S(S(S(Z)))`!
                push_unique(mk_rec(0, {d2}));
            } else {
                // List-like: add `cons(1, nil)` so `[1]` vs `[0]` tests non-commutativity!
                push_unique(mk_rec(1, {base0}));
            }
        } else if (self_positions.size() == 2) {
            // Binary Tree-like `node(..., left, right)`:
            // Produce: node(0, leaf, leaf), node(1, node(0, leaf, leaf), leaf), node(0, leaf, node(1, leaf, leaf))!
            QcVal d1 = mk_rec(0, {base0, base0});
            push_unique(d1);
            push_unique(mk_rec(1, {d1, base0})); // Left-heavy asymmetric tree!
            push_unique(mk_rec(0, {base0, d1})); // Right-heavy asymmetric tree!
        } else {
            std::vector<QcVal> ch(self_positions.size(), base0);
            push_unique(mk_rec(0, ch));
        }
    }

    return out;
}

QuickCheckResult GroundQuickChecker::check_universal(std::span<TermVariable* const> vars, Term* body) {
    if (!body || vars.empty() || vars.size() > 4 || rules_.empty()) {
        return QuickCheckResult::Pass;
    }

    std::vector<const std::vector<QcVal>*> domains;
    domains.reserve(vars.size());
    for (TermVariable* v : vars) {
        const auto& dom = get_test_values(v->sort());
        if (dom.empty()) return QuickCheckResult::Pass;
        domains.push_back(&dom);
    }

    // Limit per-variable fanout so total tuples <= 24 (runs in microseconds!).
    std::vector<size_t> lims(vars.size());
    for (size_t i = 0; i < vars.size(); ++i) {
        size_t cap = (vars.size() <= 2) ? 4 : ((vars.size() == 3) ? 3 : 2);
        lims[i] = std::min(domains[i]->size(), cap);
    }

    std::vector<size_t> idxs(vars.size(), 0);
    std::unordered_map<const TermVariable*, QcVal> env;
    constexpr size_t kMaxTuples = 24;
    size_t tested = 0;

    while (tested < kMaxTuples) {
        env.clear();
        for (size_t i = 0; i < vars.size(); ++i) {
            env.emplace(vars[i], (*domains[i])[idxs[i]]);
        }
        int fuel = 256;
        auto res = eval_term(body, env, fuel, /*depth=*/0);
        if (res && res->kind == QcVal::Kind::Bool && !res->bval) {
            return QuickCheckResult::Falsified;
        }
        ++tested;

        // Increment mixed-radix tuple counter.
        size_t pos = vars.size();
        while (pos > 0) {
            --pos;
            if (++idxs[pos] < lims[pos]) break;
            idxs[pos] = 0;
            if (pos == 0) return QuickCheckResult::Pass;
        }
    }
    return QuickCheckResult::Pass;
}

} // namespace helix::induct
