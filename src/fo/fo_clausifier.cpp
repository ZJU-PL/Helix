#include "fo/fo_clausifier.hpp"
#include "fo/fo_clausifier_internal.hpp"

#include "fo/fo_arith.hpp"
#include "logic/function_symbol.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"

#include <algorithm>
#include <array>
#include <unordered_map>
#include <unordered_set>

namespace helix::fo {

namespace detail {

bool is_fo_sort_supported(const Sort* s, int depth) {
    if (!s || depth > 8) return false;
    const Sort* rs = s->real_sort();
    if (rs->is_bool_sort()) return true;
    if (rs->is_numeric_sort() || rs->is_bitvec_sort()) return true;
    if (rs->is_array_sort() || rs->is_datatype_sort()) {
        for (Sort* a : rs->args()) {
            if (!is_fo_sort_supported(a, depth + 1)) return false;
        }
        return true;
    }
    if (rs->is_fp_sort() || rs->is_rm_sort() || rs->is_finite_field_sort() ||
        rs->is_string_sort() || rs->is_reglan_sort()) {
        return false;
    }
    return !rs->is_internal();
}

bool sort_mentions_theory(const Sort* s, int depth) {
    if (!s || depth > 8) return false;
    const Sort* rs = s->real_sort();
    if (is_theory_sort(rs)) return true;
    for (Sort* a : rs->args()) {
        if (sort_mentions_theory(a, depth + 1)) return true;
    }
    return false;
}

bool is_inductive_adt_sort(const Sort* s) noexcept {
    if (!s) return false;
    const Sort* rs = s->real_sort();
    if (!rs->is_datatype_sort()) return false;
    const SortSymbol* sym = rs->symbol();
    if (!sym) return false;
    const auto& ctors = sym->dt_constructors();
    if (ctors.size() < 2) return false;
    for (const auto& c : ctors) {
        for (Sort* ss : c.selector_sorts) {
            if (!ss) continue;
            Sort* inst = (sym->num_params() > 0) ? ss->map_sort(rs->args())->real_sort()
                                                 : ss->real_sort();
            if (inst->equals_sort(rs)) return true;
            if (inst->is_datatype_sort() && inst->symbol() == sym) return true;
        }
    }
    return false;
}

bool sort_mentions_inductive(const Sort* s, int depth) noexcept {
    if (!s || depth > 8) return false;
    const Sort* rs = s->real_sort();
    if (rs->is_int_sort() || is_inductive_adt_sort(rs)) return true;
    for (Sort* a : rs->args()) {
        if (sort_mentions_inductive(a, depth + 1)) return true;
    }
    return false;
}

bool term_size_le(const Term* root, uint32_t limit) noexcept {
    if (!root) return true;
    uint32_t count = 0;
    std::vector<const Term*> stk{root};
    while (!stk.empty()) {
        const Term* t = stk.back();
        stk.pop_back();
        if (!t) continue;
        if (++count > limit) return false;
        switch (t->kind()) {
            case TermKind::Annotated:
                stk.push_back(t->as_annot()->subterm());
                break;
            case TermKind::Application:
                for (Term* p : t->as_app()->parameters()) stk.push_back(p);
                break;
            case TermKind::Quantified:
                stk.push_back(t->as_quant()->subformula());
                break;
            case TermKind::Let:
                for (Term* v : t->as_let()->values()) stk.push_back(v);
                stk.push_back(t->as_let()->subterm());
                break;
            case TermKind::Match:
                stk.push_back(t->as_match()->data_term());
                for (const auto& c : t->as_match()->cases()) stk.push_back(c.body);
                break;
            default:
                break;
        }
    }
    return true;
}

bool is_large_top_distinct(const Term* t) noexcept {
    t = unwrap_annot(const_cast<Term*>(t));
    if (!t || !t->is_application()) return false;
    const auto* app = t->as_app();
    if (!app->function()->is_intern() || app->function()->name() != smtlib::DISTINCT) return false;
    if (app->num_params() <= 16) return false;
    return !app->parameters()[0]->sort()->real_sort()->is_bool_sort();
}

bool is_compound_formula(const Term* t) noexcept {
    t = unwrap_annot(const_cast<Term*>(t));
    if (!t) return false;
    if (t->is_quantified() || t->is_let()) return true;
    if (!t->is_application()) return false;
    const auto* app = t->as_app();
    if (!app->function()->is_intern()) return false;
    const std::string_view nm = app->function()->name();
    return nm == smtlib::AND || nm == smtlib::OR || nm == smtlib::IMPLIES ||
           nm == smtlib::XOR || nm == smtlib::ITE || nm == smtlib::NOT;
}

bool is_strong_conjecture_assertion(Theory& th, const Term* t) {
    if (!t) return false;
    t = unwrap_annot(const_cast<Term*>(t));
    if (t->is_quantified() && t->as_quant()->is_exists()) return true;
    if (t->is_application()) {
        const auto* app = t->as_app();
        const std::string_view nm = app->function()->name();
        if (nm == smtlib::NOT && app->num_params() == 1) {
            Term* inner = unwrap_annot(app->parameters()[0]);
            if (inner && is_compound_formula(inner)) return true;
        }
        // Boogie/Verus/Dafny guarded negated VC: `(=> flag (not <compound/quantified>))`
        if (nm == smtlib::IMPLIES && app->num_params() == 2) {
            Term* lhs = unwrap_annot(app->parameters()[0]);
            Term* rhs = unwrap_annot(app->parameters()[1]);
            if (rhs == th.false_term()) return true;
            if (lhs && !term_contains_quantifier(lhs) && rhs && rhs->is_application() &&
                rhs->as_app()->function()->name() == smtlib::NOT &&
                rhs->as_app()->num_params() == 1 &&
                is_compound_formula(rhs->as_app()->parameters()[0])) {
                return true;
            }
        }
    }
    return false;
}

bool is_negated_conjecture_assertion(Theory& th, const Term* t) {
    if (!t) return false;
    t = unwrap_annot(const_cast<Term*>(t));
    if (is_large_top_distinct(t)) return false;
    if (is_strong_conjecture_assertion(th, t)) return true;
    if (!term_contains_quantifier(t)) return true;
    return false;
}


bool FoClausifier::run(std::span<Term* const> assertions) {
    std::vector<std::pair<uint32_t, Term*>> clean;
    clean.reserve(assertions.size());
    const bool has_omap = !opts_.origin_map.empty() && opts_.origin_map.size() == assertions.size();
    for (size_t ai = 0; ai < assertions.size(); ++ai) {
        if (is_expired()) return false;
        Term* a = assertions[ai];
        if (!a) continue;
        Term* t = expand_definitions(th_, formula_unlet(strip_annotations(a)));
        if (!t || !check_eligible(t)) return false;
        t = desugar_matches(t);
        if (!t) return false;
        t = miniscope(t, /*pol=*/true, /*depth=*/0);
        if (!t) return false;
        const uint32_t orig_idx = has_omap ? opts_.origin_map[ai] : static_cast<uint32_t>(ai);
        clean.emplace_back(orig_idx, t);
    }

    res_.has_theory = has_theory_;
    res_.has_inductive_sort = has_inductive_sort_;
    if (has_theory_ || has_inductive_sort_) {
        res_.theory_ctx.src_theory = &th_;
        res_.theory_ctx.has_theory = has_theory_;
        res_.theory_ctx.has_inductive_sort = has_inductive_sort_;
    }

    // Clausify all regular assertions FIRST, deferring giant top-level `(distinct ...)`
    // axioms so we know the exact active symbol set (`sym_map_`) before encoding them!
    std::vector<std::pair<uint32_t, Term*>> deferred_distincts;
    for (const auto& [orig_ai, a] : clean) {
        if (is_expired() || clause_limit_hit_) {
            res_.clause_limit_hit = clause_limit_hit_;
            return false;
        }
        if (is_large_top_distinct(a)) {
            deferred_distincts.emplace_back(orig_ai, a);
            continue;
        }
        current_origin_ = orig_ai;
        const size_t before = res_.clauses.size();
        const bool is_seed = is_negated_conjecture_assertion(th_, a);
        std::vector<FoTermId> univ_vars;
        std::unordered_map<TermVariable*, FoTermId> env;
        uint16_t next_var_idx = 0;
        if (!clausify_top(a, true, univ_vars, next_var_idx, env, /*split_depth=*/0)) {
            res_.clause_limit_hit = clause_limit_hit_;
            return false;
        }
        if (res_.trivially_unsat) {
            res_.eligible = true;
            return true;
        }
        if (is_seed) {
            for (size_t ci = before; ci < res_.clauses.size(); ++ci) {
                res_.seed_clauses.push_back(static_cast<uint32_t>(ci));
            }
        }
    }
    for (const auto& [orig_ai, a] : deferred_distincts) {
        if (is_expired() || clause_limit_hit_) {
            res_.clause_limit_hit = clause_limit_hit_;
            return false;
        }
        current_origin_ = orig_ai;
        if (!clausify_large_top_distinct(a->as_app())) {
            res_.clause_limit_hit = clause_limit_hit_;
            return false;
        }
        if (res_.trivially_unsat) {
            res_.eligible = true;
            return true;
        }
    }
    if (is_expired() || clause_limit_hit_) {
        res_.clause_limit_hit = clause_limit_hit_;
        return false;
    }

    // Emit DT axioms BEFORE Bool proxy axioms because Bool-field DT constructors
    // (e.g. `box : Bool -> Box`) may lazily trigger Bool proxy sort creation!
    // Background theory axioms depend on zero user assertions.
    current_origin_ = kNoOrigin;
    emit_dt_axioms();
    emit_bool_proxy_axioms();

    // Clausifier-level preprocessing: duplicate removal, ground constant-equality
    // propagation, ground unit subsumption/resolution, acyclic function/predicate
    // definition elimination, pure predicate elimination, and bounded BCE.
    preprocess_clauses();
    if (res_.trivially_unsat) {
        res_.eligible = true;
        return true;
    }

    for (const auto& cl : res_.clauses) {
        std::vector<FoSymId> syms;
        for (const FoLit& l : cl) {
            arena_.collect_syms(l.lhs, syms);
            if (l.is_eq) arena_.collect_syms(l.rhs, syms);
        }
        for (FoSymId s : syms) ++arena_.sym_info_mut(s).freq;
    }
    arena_.detect_curried_apps();
    arena_.assign_kbo_precedences();

    res_.has_theory = has_theory_;
    res_.has_dt = !seen_dt_sorts_.empty();
    res_.has_bool_proxy = has_bool_proxy_;
    res_.has_inductive_sort = has_inductive_sort_;
    res_.clause_limit_hit = clause_limit_hit_;
    res_.sat_complete = !has_theory_ && !res_.has_dt && !has_bool_proxy_ &&
                        !has_inductive_sort_ && !opts_.is_sine_filtered &&
                        !clause_limit_hit_ && !sat_incomplete_;
    res_.eligible = true;
    return true;
}

bool FoClausifier::should_expand_bool_quant(const QuantifiedFormula* q) const noexcept {
    if (bool_expand_budget_ == 0) return false;
    size_t n_bool = 0;
    for (TermVariable* v : q->variables()) {
        if (v->sort()->real_sort()->is_bool_sort()) ++n_bool;
    }
    return n_bool > 0 && n_bool <= 2;
}


void FoClausifier::mark_trivial_unsat() {
    res_.trivially_unsat = true;
    res_.unsat_origins.clear();
    if (current_origin_ != kNoOrigin) {
        res_.unsat_origins.push_back(current_origin_);
    }
    if (proof_) {
        uint32_t ax = proof_->record_custom_step("axiom", {}, "$false",
                                                 current_origin_ != kNoOrigin ? current_origin_ : kNoOriginIdx);
        res_.unsat_proof_id = proof_->record_step("clausify", {ax}, {},
                                                  current_origin_ != kNoOrigin ? current_origin_ : kNoOriginIdx);
    }
}


void FoClausifier::sync_theory_ctx_sort(FoSortId id, Sort* rs) {
    if (!has_theory_ && !has_inductive_sort_) return;
    if (res_.theory_ctx.sort_to_helix.size() <= id) {
        res_.theory_ctx.sort_to_helix.resize(static_cast<size_t>(id) + 1, nullptr);
        res_.theory_ctx.sort_is_theory.resize(static_cast<size_t>(id) + 1, 0u);
    }
    res_.theory_ctx.sort_to_helix[id] = rs;
    res_.theory_ctx.sort_is_theory[id] = (rs && is_theory_sort(rs)) ? 1u : 0u;
}


void FoClausifier::sync_theory_ctx_sym(FoSymId id, FunctionSymbol* fn, Term* cterm) {
    if (!has_theory_ && !has_inductive_sort_) return;
    if (res_.theory_ctx.sym_to_helix_fn.size() <= id) {
        res_.theory_ctx.sym_to_helix_fn.resize(static_cast<size_t>(id) + 1, nullptr);
        res_.theory_ctx.sym_to_helix_const.resize(static_cast<size_t>(id) + 1, nullptr);
    }
    res_.theory_ctx.sym_to_helix_fn[id] = fn;
    res_.theory_ctx.sym_to_helix_const[id] = cterm;
}


FoSortId FoClausifier::get_bool_proxy_sort() {
    if (!has_bool_proxy_) {
        has_bool_proxy_ = true;
        bool_proxy_sort_ = arena_.add_sort("@fo_bool");
        bool_true_sym_ = arena_.add_sym("@fo_true", {}, bool_proxy_sort_, false, false, true,
                                        /*is_theory=*/false, /*is_dt_builtin=*/true);
        bool_false_sym_ = arena_.add_sym("@fo_false", {}, bool_proxy_sort_, false, false, true,
                                         /*is_theory=*/false, /*is_dt_builtin=*/true);
        if (has_theory_ || has_inductive_sort_) {
            sync_theory_ctx_sort(bool_proxy_sort_, nullptr);
            sync_theory_ctx_sym(bool_true_sym_, nullptr, nullptr);
            sync_theory_ctx_sym(bool_false_sym_, nullptr, nullptr);
            res_.theory_ctx.bool_proxy_sort = bool_proxy_sort_;
            res_.theory_ctx.bool_true_sym = bool_true_sym_;
            res_.theory_ctx.bool_false_sym = bool_false_sym_;
        }
    }
    return bool_proxy_sort_;
}


void FoClausifier::emit_bool_proxy_axioms() {
    if (!has_bool_proxy_) return;
    FoTermId tt = arena_.mk_const(bool_true_sym_);
    FoTermId ff = arena_.mk_const(bool_false_sym_);
    emit_clause({FoLit{false, true, tt, ff}});
    FoTermId x = make_var(bool_proxy_sort_, 0);
    emit_clause({FoLit{true, true, x, tt}, FoLit{true, true, x, ff}});
}


FoSortId FoClausifier::get_or_add_sort(Sort* s, bool as_arg_sort) {
    Sort* rs = s->real_sort();
    if (rs->is_bool_sort()) {
        return as_arg_sort ? get_bool_proxy_sort() : kBoolSortId;
    }
    if (auto it = sort_map_.find(rs); it != sort_map_.end()) return it->second;
    FoSortId id = arena_.add_sort(rs->to_string());
    sort_map_[rs] = id;
    sync_theory_ctx_sort(id, rs);
    if (rs->is_datatype_sort()) {
        seen_dt_sorts_.push_back(rs);
    }
    return id;
}


FoSymId FoClausifier::get_or_add_sym(FunctionSymbol* fn, bool is_pred) {
    if (auto it = sym_map_.find(fn); it != sym_map_.end()) return it->second;
    std::vector<FoSortId> arg_s;
    arg_s.reserve(fn->num_params());
    for (Sort* ps : fn->param_sorts()) {
        arg_s.push_back(get_or_add_sort(ps, /*as_arg_sort=*/true));
    }
    FoSortId ret_s = is_pred ? kBoolSortId : get_or_add_sort(fn->return_sort(), /*as_arg_sort=*/true);
    const bool is_dt = fn->is_constructor() || fn->is_selector() || fn->is_tester();
    const bool is_th = fn->is_intern() && !is_dt;
    std::string nm = fn->indexed_name();
    FoSymId id = arena_.add_sym(std::move(nm), std::move(arg_s), ret_s,
                                is_pred, /*is_skolem=*/false, fn->is_constructor(),
                                is_th, is_dt, /*is_aux_def=*/false);
    sym_map_[fn] = id;
    sync_theory_ctx_sym(id, fn, nullptr);
    return id;
}


FoSymId FoClausifier::get_or_add_const_sym(Term* ct) {
    if (auto it = const_sym_map_.find(ct); it != const_sym_map_.end()) return it->second;
    FoSortId ret_s = get_or_add_sort(ct->sort(), /*as_arg_sort=*/true);
    // Canonicalize numeric constants (Numeral/Decimal/RationalVal) by exact `(sort, Rational)` value!
    if (ct->is_constant() && ct->sort()->real_sort()->is_numeric_sort()) {
        const auto* c = ct->as_const();
        const auto ck = c->const_kind();
        if ((ck == ConstantKind::Numeral || ck == ConstantKind::Decimal ||
             ck == ConstantKind::RationalVal) && c->rational().is_rational()) {
            NumConstKey key{ret_s, c->rational()};
            if (auto nit = num_const_map_.find(key); nit != num_const_map_.end()) {
                const_sym_map_[ct] = nit->second;
                return nit->second;
            }
            std::string nm = "@th_c_" + std::to_string(const_ctr_++);
            FoSymId id = arena_.add_sym(std::move(nm), {}, ret_s,
                                        /*is_pred=*/false, /*is_skolem=*/false, /*is_ctor=*/false,
                                        /*is_theory=*/true, /*is_dt_builtin=*/false, /*is_aux_def=*/false);
            const_sym_map_[ct] = id;
            num_const_map_.emplace(std::move(key), id);
            sync_theory_ctx_sym(id, nullptr, ct);
            return id;
        }
    }
    std::string nm = "@th_c_" + std::to_string(const_ctr_++);
    FoSymId id = arena_.add_sym(std::move(nm), {}, ret_s,
                                /*is_pred=*/false, /*is_skolem=*/false, /*is_ctor=*/false,
                                /*is_theory=*/true, /*is_dt_builtin=*/false, /*is_aux_def=*/false);
    const_sym_map_[ct] = id;
    sync_theory_ctx_sym(id, nullptr, ct);
    return id;
}


std::vector<FoTermId> FoClausifier::collect_dep_vars(
    const Term* root,
    const std::vector<FoTermId>& univ_vars,
    const std::unordered_map<TermVariable*, FoTermId>& env) const {
    if (univ_vars.empty() || !root) return {};
    std::vector<FoTermId> found;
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
                    arena_.collect_vars(it->second, found);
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
            case TermKind::Match:
                stk.push_back(t->as_match()->data_term());
                for (const auto& c : t->as_match()->cases()) stk.push_back(c.body);
                break;
            default:
                break;
        }
    }
    std::vector<FoTermId> deps;
    for (FoTermId uv : univ_vars) {
        if (std::find(found.begin(), found.end(), uv) != found.end()) {
            deps.push_back(uv);
        }
    }
    return deps;
}


FoSymId FoClausifier::make_skolem(const std::vector<FoTermId>& dep_vars, FoSortId ret_sort) {
    std::vector<FoSortId> arg_s;
    arg_s.reserve(dep_vars.size());
    for (FoTermId v : dep_vars) arg_s.push_back(var_sort(v));
    FoSymId id = arena_.add_sym("@fo_sk_" + std::to_string(sk_ctr_++),
                                std::move(arg_s), ret_sort, false, true, false,
                                /*is_theory=*/false, /*is_dt_builtin=*/false, /*is_aux_def=*/false);
    sync_theory_ctx_sym(id, nullptr, nullptr);
    return id;
}


FoSymId FoClausifier::make_aux_pred(const std::vector<FoTermId>& dep_vars) {
    std::vector<FoSortId> arg_s;
    arg_s.reserve(dep_vars.size());
    for (FoTermId v : dep_vars) arg_s.push_back(var_sort(v));
    FoSymId id = arena_.add_sym("@fo_def_" + std::to_string(def_ctr_++),
                                std::move(arg_s), kBoolSortId, true, false, false,
                                /*is_theory=*/false, /*is_dt_builtin=*/false, /*is_aux_def=*/true);
    sync_theory_ctx_sym(id, nullptr, nullptr);
    return id;
}

// Sound Miniscoping (Vampire-style quantifier scope reduction):
// Drops vacuous quantifier variables, distributes ∀ over ∧ / ∃ over ∨, and pulls
// variable-independent conjuncts/disjuncts out of quantifiers to minimize Skolem arities!

Term* FoClausifier::miniscope(Term* f, bool pol, uint32_t depth) {
    f = unwrap_annot(f);
    if (!f || depth >= 12) return f;

    if (f->is_application()) {
        auto* app = f->as_app();
        const std::string_view nm = app->function()->name();
        if (nm == smtlib::NOT && app->num_params() == 1) {
            Term* sub = miniscope(app->parameters()[0], !pol, depth + 1);
            return (sub == app->parameters()[0]) ? f : static_cast<Term*>(th_.mk_not(sub));
        }
        if (nm == smtlib::AND || nm == smtlib::OR) {
            std::vector<Term*> args;
            args.reserve(app->num_params());
            bool ch = false;
            for (Term* p : app->parameters()) {
                Term* np = miniscope(p, pol, depth + 1);
                if (np != p) ch = true;
                args.push_back(np);
            }
            if (!ch) return f;
            return (nm == smtlib::AND) ? static_cast<Term*>(th_.mk_and(args))
                                       : static_cast<Term*>(th_.mk_or(args));
        }
        if (nm == smtlib::IMPLIES && app->num_params() == 2) {
            Term* na = miniscope(app->parameters()[0], !pol, depth + 1);
            Term* nb = miniscope(app->parameters()[1], pol, depth + 1);
            if (na == app->parameters()[0] && nb == app->parameters()[1]) return f;
            return th_.mk_implies(na, nb);
        }
        return f;
    }

    if (!f->is_quantified()) return f;

    auto* q = f->as_quant();
    const bool is_forall = q->is_forall();
    Term* body = miniscope(q->subformula(), pol, depth + 1);
    if (!body) return f;

    auto filter_vars_for = [](std::span<TermVariable* const> vars, Term* sub) {
        compute_free_vars(sub);
        const auto& fvs = sub->free_vars();
        std::vector<TermVariable*> used;
        for (TermVariable* v : vars) {
            if (std::find(fvs.begin(), fvs.end(), v) != fvs.end()) {
                used.push_back(v);
            }
        }
        return used;
    };

    auto wrap_q = [&](const std::vector<TermVariable*>& vs, Term* sub) -> Term* {
        if (vs.empty()) return sub;
        return th_.quantified_formula(q->quantifier(), vs, sub);
    };

    // 1. Drop vacuous quantified variables.
    std::vector<TermVariable*> active_vars = filter_vars_for(q->variables(), body);
    if (active_vars.empty()) return body;

    // 2. Push quantifier inside matching associative connective (∀ into ∧, ∃ into ∨).
    if (body->is_application()) {
        auto* bapp = body->as_app();
        const std::string_view bnm = bapp->function()->name();
        if ((is_forall && bnm == smtlib::AND) || (!is_forall && bnm == smtlib::OR)) {
            std::vector<Term*> pushed;
            pushed.reserve(bapp->num_params());
            for (Term* p : bapp->parameters()) {
                auto pvars = filter_vars_for(active_vars, p);
                Term* qp = wrap_q(pvars, p);
                pushed.push_back(miniscope(qp, pol, depth + 1));
            }
            return is_forall ? static_cast<Term*>(th_.mk_and(pushed))
                             : static_cast<Term*>(th_.mk_or(pushed));
        }

        // 3. Pull variable-independent siblings out of dual connective (∀ over ∨, ∃ over ∧).
        if ((is_forall && bnm == smtlib::OR) || (!is_forall && bnm == smtlib::AND)) {
            std::vector<Term*> indep;
            std::vector<Term*> dep;
            for (Term* p : bapp->parameters()) {
                auto pvars = filter_vars_for(active_vars, p);
                if (pvars.empty()) indep.push_back(p);
                else dep.push_back(p);
            }
            if (!indep.empty()) {
                if (dep.empty()) return body;
                Term* dep_comb = (dep.size() == 1)
                                     ? dep[0]
                                     : (is_forall ? static_cast<Term*>(th_.mk_or(dep))
                                                  : static_cast<Term*>(th_.mk_and(dep)));
                Term* qdep = miniscope(wrap_q(active_vars, dep_comb), pol, depth + 1);
                indep.push_back(qdep);
                return is_forall ? static_cast<Term*>(th_.mk_or(indep))
                                 : static_cast<Term*>(th_.mk_and(indep));
            }
        }

        // 4. Pull quantifier-independent premise out of `∀vs. (A => B)`!
        if (is_forall && bnm == smtlib::IMPLIES && bapp->num_params() == 2) {
            Term* a = bapp->parameters()[0];
            Term* b = bapp->parameters()[1];
            auto avars = filter_vars_for(active_vars, a);
            auto bvars = filter_vars_for(active_vars, b);
            if (avars.empty()) {
                Term* qb = miniscope(wrap_q(bvars, b), pol, depth + 1);
                return th_.mk_implies(a, qb);
            }
        }
    }

    if (active_vars.size() == q->variables().size() && body == q->subformula()) {
        return f;
    }
    return wrap_q(active_vars, body);
}


Term* FoClausifier::desugar_matches(Term* root) {
    if (!root) return nullptr;
    return transform_term(th_, root, [&](Term* t) -> Term* {
        if (!t || !t->is_match()) return t;
        const auto* m = t->as_match();
        Term* data = m->data_term();
        Sort* rs = data->sort()->real_sort();
        if (!rs->is_datatype_sort()) return t;
        SortSymbol* sym = rs->symbol();
        auto dt_args = rs->args();
        const auto& cases = m->cases();
        if (cases.empty()) return t;

        Term* acc = nullptr;
        for (size_t idx = cases.size(); idx > 0; --idx) {
            const auto& mc = cases[idx - 1];
            Term* body = mc.body;
            if (mc.constructor == nullptr) {
                if (mc.vars.size() == 1) {
                    std::unordered_map<TermVariable*, Term*> sm{{mc.vars[0], data}};
                    body = substitute_term(th_, body, sm);
                }
                acc = body;
            } else {
                const auto& ctors = sym->dt_constructors();
                size_t ci = ctors.size();
                for (size_t k = 0; k < ctors.size(); ++k) {
                    if (ctors[k].name == mc.constructor->name()) {
                        ci = k;
                        break;
                    }
                }
                if (ci >= ctors.size()) return t;
                if (!mc.vars.empty()) {
                    std::unordered_map<TermVariable*, Term*> sm;
                    for (size_t vi = 0; vi < mc.vars.size() && vi < ctors[ci].selectors.size(); ++vi) {
                        FunctionSymbol* sfn = th_.instantiate_dt_selector(sym, ci, vi, dt_args);
                        sm[mc.vars[vi]] = th_.term(sfn, data);
                    }
                    body = substitute_term(th_, body, sm);
                }
                if (!acc) {
                    acc = body;
                } else {
                    FunctionSymbol* tfn = th_.instantiate_dt_tester(sym, ctors[ci].name, rs);
                    Term* cond = th_.term(tfn, data);
                    acc = th_.term(smtlib::ITE, std::array<Term*, 3>{cond, body, acc});
                }
            }
        }
        return acc ? acc : t;
    });
}


bool FoClausifier::check_eligible(const Term* root) {
    std::unordered_set<const Term*> vis;
    std::vector<const Term*> stk{root};
    while (!stk.empty()) {
        const Term* t = stk.back();
        stk.pop_back();
        if (!t || !vis.insert(t).second) continue;
        if (!is_fo_sort_supported(t->sort())) return false;
        if (sort_mentions_theory(t->sort())) has_theory_ = true;
        if (sort_mentions_inductive(t->sort())) has_inductive_sort_ = true;
        switch (t->kind()) {
            case TermKind::Lambda:
                return false;
            case TermKind::Constant: {
                const auto* c = t->as_const();
                switch (c->const_kind()) {
                    case ConstantKind::Numeral:
                    case ConstantKind::Decimal:
                    case ConstantKind::RationalVal:
                    case ConstantKind::BitVec:
                        has_theory_ = true;
                        break;
                    default:
                        return false;
                }
                break;
            }
            case TermKind::Variable:
                break;
            case TermKind::Annotated:
                stk.push_back(t->as_annot()->subterm());
                break;
            case TermKind::Let:
                for (Term* v : t->as_let()->values()) stk.push_back(v);
                stk.push_back(t->as_let()->subterm());
                break;
            case TermKind::Match:
                stk.push_back(t->as_match()->data_term());
                for (const auto& c : t->as_match()->cases()) stk.push_back(c.body);
                break;
            case TermKind::Quantified:
                for (TermVariable* v : t->as_quant()->variables()) {
                    if (!is_fo_sort_supported(v->sort())) return false;
                    if (sort_mentions_theory(v->sort())) has_theory_ = true;
                    if (sort_mentions_inductive(v->sort())) has_inductive_sort_ = true;
                }
                stk.push_back(t->as_quant()->subformula());
                break;
            case TermKind::Application: {
                const auto* app = t->as_app();
                const FunctionSymbol* fn = app->function();
                const std::string_view nm = fn->name();
                for (Sort* ps : fn->param_sorts()) {
                    if (!is_fo_sort_supported(ps)) return false;
                    if (sort_mentions_theory(ps)) has_theory_ = true;
                    if (sort_mentions_inductive(ps)) has_inductive_sort_ = true;
                }
                if (!is_fo_sort_supported(fn->return_sort())) return false;
                if (sort_mentions_theory(fn->return_sort())) has_theory_ = true;
                if (sort_mentions_inductive(fn->return_sort())) has_inductive_sort_ = true;

                if (fn->is_constructor() || fn->is_selector() || fn->is_tester()) {
                    // Supported (DT fields with Int/Real/BV/Array also set has_theory_ above)
                } else if (fn->is_intern()) {
                    if (nm == "true" || nm == "false" || nm == smtlib::NOT ||
                        nm == smtlib::AND || nm == smtlib::OR || nm == smtlib::IMPLIES ||
                        nm == smtlib::XOR || nm == smtlib::EQUALS || nm == smtlib::DISTINCT ||
                        nm == smtlib::ITE) {
                        // Core Bool / Eq / ITE
                    } else {
                        // Interpreted theory function/predicate (Int/Real/BV/Array)
                        if (nm.empty() || nm[0] == '@' || fn->is_pairwise()) return false;
                        const bool homog_bin =
                            (fn->num_params() == 2 &&
                             fn->param_sorts()[0]->equals_sort(fn->return_sort()) &&
                             fn->param_sorts()[1]->equals_sort(fn->return_sort()));
                        const bool arity_ok =
                            (app->num_params() == fn->num_params()) ||
                            ((fn->is_left_assoc() || fn->is_right_assoc()) && homog_bin && app->num_params() >= 2) ||
                            (fn->is_chainable() && fn->num_params() == 2 && app->num_params() >= 2);
                        if (!arity_ok) return false;
                        has_theory_ = true;
                    }
                }
                for (Term* p : app->parameters()) stk.push_back(p);
                break;
            }
        }
    }
    return true;
}

// Normalize total-order theory comparisons (`>`, `>=`, `<=` -> `<`; `bvugt`/`bvuge`/`bvule` -> `bvult`;
// `bvsgt`/`bvsge`/`bvsle` -> `bvslt`) so complementary bounds unify directly in FO Superposition!

bool FoClausifier::normalize_order_atom(const ApplicationTerm* app, bool pol, Term*& out_term, bool& out_pol) {
    if (app->num_params() != 2 || !app->function()->is_intern()) return false;
    const std::string_view nm = app->function()->name();
    Term* a = app->parameters()[0];
    Term* b = app->parameters()[1];
    const Sort* rs = a->sort()->real_sort();
    if (rs->is_numeric_sort()) {
        if (nm == ">") {
            out_term = th_.term("<", std::array<Term*, 2>{b, a});
            out_pol = pol;
            return true;
        }
        if (nm == ">=") {
            out_term = th_.term("<", std::array<Term*, 2>{a, b});
            out_pol = !pol;
            return true;
        }
        if (nm == "<=") {
            out_term = th_.term("<", std::array<Term*, 2>{b, a});
            out_pol = !pol;
            return true;
        }
    } else if (rs->is_bitvec_sort()) {
        if (nm == "bvugt") {
            out_term = th_.term("bvult", std::array<Term*, 2>{b, a});
            out_pol = pol;
            return true;
        }
        if (nm == "bvuge") {
            out_term = th_.term("bvult", std::array<Term*, 2>{a, b});
            out_pol = !pol;
            return true;
        }
        if (nm == "bvule") {
            out_term = th_.term("bvult", std::array<Term*, 2>{b, a});
            out_pol = !pol;
            return true;
        }
        if (nm == "bvsgt") {
            out_term = th_.term("bvslt", std::array<Term*, 2>{b, a});
            out_pol = pol;
            return true;
        }
        if (nm == "bvsge") {
            out_term = th_.term("bvslt", std::array<Term*, 2>{a, b});
            out_pol = !pol;
            return true;
        }
        if (nm == "bvsle") {
            out_term = th_.term("bvslt", std::array<Term*, 2>{b, a});
            out_pol = !pol;
            return true;
        }
    }
    return false;
}


bool FoClausifier::is_commutative_theory_op(const FunctionSymbol* fn) noexcept {
    if (!fn || !fn->is_intern() || fn->num_params() != 2) return false;
    const std::string_view nm = fn->name();
    return nm == "+" || nm == "*" || nm == "bvadd" || nm == "bvmul" ||
           nm == "bvand" || nm == "bvor" || nm == "bvxor";
}


FoTermId FoClausifier::mk_comm_pair(FoSymId sid, FoTermId a, FoTermId b) {
    auto rank = [&](FoTermId x) noexcept -> std::pair<uint8_t, FoTermId> {
        if (is_var(x)) return {3u, x};
        if (arena_.is_ground(x)) return {arena_.arity_of(x) == 0 ? 0u : 1u, x};
        return {2u, x};
    };
    if (rank(b) < rank(a)) std::swap(a, b);
    std::array<FoTermId, 2> pair{a, b};
    return arena_.mk_app(sid, pair);
}


Term* FoClausifier::binarize_chainable(const ApplicationTerm* app) {
    std::vector<Term*> conj;
    conj.reserve(app->num_params() - 1);
    FunctionSymbol* fn = app->function();
    for (size_t i = 0; i + 1 < app->num_params(); ++i) {
        conj.push_back(th_.term(fn, app->parameters()[i], app->parameters()[i + 1]));
    }
    return th_.mk_and(conj);
}


Term* FoClausifier::binarize_implies(const ApplicationTerm* app) {
    const size_t n = app->num_params();
    Term* cur = app->parameters()[n - 1];
    for (size_t i = n - 1; i > 0; --i) {
        cur = th_.mk_implies(app->parameters()[i - 1], cur);
    }
    return cur;
}


Term* FoClausifier::binarize_eq_chain(const ApplicationTerm* app) {
    std::vector<Term*> conj;
    conj.reserve(app->num_params() - 1);
    for (size_t i = 0; i + 1 < app->num_params(); ++i) {
        conj.push_back(th_.mk_eq(app->parameters()[i], app->parameters()[i + 1]));
    }
    return th_.mk_and(conj);
}


Term* FoClausifier::binarize_xor(const ApplicationTerm* app) {
    Term* cur = app->parameters()[0];
    for (size_t i = 1; i < app->num_params(); ++i) {
        cur = th_.term(smtlib::XOR, std::array<Term*, 2>{cur, app->parameters()[i]});
    }
    return cur;
}


bool FoClausifier::translate_term(Term* t,
                    std::vector<FoTermId>& univ_vars,
                    uint16_t& next_var_idx,
                    std::unordered_map<TermVariable*, FoTermId>& env,
                    FoTermId& out) {
    t = unwrap_annot(t);
    if (!t) return false;

    if (t->sort()->real_sort()->is_bool_sort()) {
        FoSortId bs = get_bool_proxy_sort();
        if (t == th_.true_term()) {
            out = arena_.mk_const(bool_true_sym_);
            return true;
        }
        if (t == th_.false_term()) {
            out = arena_.mk_const(bool_false_sym_);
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
        auto deps = collect_dep_vars(t, univ_vars, env);
        FoSymId bsym = make_skolem(deps, bs);
        FoTermId bterm = arena_.mk_app(bsym, deps);
        FoTermId tt = arena_.mk_const(bool_true_sym_);
        FoTermId ff = arena_.mk_const(bool_false_sym_);
        if (!clausify_guarded(FoLit{true, true, bterm, tt}, t, false, univ_vars, next_var_idx, env, 0)) return false;
        if (!clausify_guarded(FoLit{true, true, bterm, ff}, t, true, univ_vars, next_var_idx, env, 0)) return false;
        out = bterm;
        return true;
    }

    if (t->is_constant()) {
        FoSymId csid = get_or_add_const_sym(t);
        out = arena_.mk_const(csid);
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
        if (fn->is_intern() && fn->name() == smtlib::ITE && app->num_params() == 3) {
            FoSortId ret_s = get_or_add_sort(app->sort(), true);
            auto deps = collect_dep_vars(app, univ_vars, env);
            FoSymId ite_sym = make_skolem(deps, ret_s);
            FoTermId ite_term = arena_.mk_app(ite_sym, deps);
            FoTermId t_then = kNullTerm, t_else = kNullTerm;
            if (!translate_term(app->parameters()[1], univ_vars, next_var_idx, env, t_then)) return false;
            if (!translate_term(app->parameters()[2], univ_vars, next_var_idx, env, t_else)) return false;

            FoLit eq_then{true, true, ite_term, t_then};
            FoLit eq_else{true, true, ite_term, t_else};
            if (!clausify_guarded(eq_then, app->parameters()[0], false, univ_vars, next_var_idx, env, 0)) return false;
            if (!clausify_guarded(eq_else, app->parameters()[0], true, univ_vars, next_var_idx, env, 0)) return false;
            out = ite_term;
            return true;
        }
        FoSymId sid = get_or_add_sym(fn, /*is_pred=*/false);
        std::vector<FoTermId> args;
        args.reserve(app->num_params());
        for (Term* p : app->parameters()) {
            FoTermId a = kNullTerm;
            if (!translate_term(p, univ_vars, next_var_idx, env, a)) return false;
            args.push_back(a);
        }
        if (args.size() > 2 && fn->num_params() == 2 && fn->is_left_assoc()) {
            const bool comm = is_commutative_theory_op(fn);
            FoTermId acc = args[0];
            for (size_t i = 1; i < args.size(); ++i) {
                if (comm) {
                    acc = mk_comm_pair(sid, acc, args[i]);
                } else {
                    std::array<FoTermId, 2> pair{acc, args[i]};
                    acc = arena_.mk_app(sid, pair);
                }
            }
            out = acc;
            return true;
        }
        if (args.size() > 2 && fn->num_params() == 2 && fn->is_right_assoc()) {
            FoTermId acc = args.back();
            for (size_t i = args.size() - 1; i > 0; --i) {
                std::array<FoTermId, 2> pair{args[i - 1], acc};
                acc = arena_.mk_app(sid, pair);
            }
            out = acc;
            return true;
        }
        if (args.size() != fn->num_params()) return false;
        if (args.size() == 2 && is_commutative_theory_op(fn)) {
            out = mk_comm_pair(sid, args[0], args[1]);
            return true;
        }
        out = arena_.mk_app(sid, args);
        return true;
    }
    return false;
}


bool FoClausifier::term_mentions_known_sym(const Term* root) const {
    if (!root) return false;
    std::vector<const Term*> stk{root};
    while (!stk.empty()) {
        const Term* t = stk.back();
        stk.pop_back();
        if (!t) continue;
        if (t->is_annotated()) {
            stk.push_back(t->as_annot()->subterm());
        } else if (t->is_application()) {
            const auto* app = t->as_app();
            if (sym_map_.count(app->function())) return true;
            for (Term* p : app->parameters()) stk.push_back(p);
        }
    }
    return false;
}

// Encode `(distinct t_1 ... t_N)` in O(N) clauses using an injective Skolem `@fo_dist_k : (deps..., S) -> Int`
// whenever `Int` is part of the logic (`@fo_dist_k(deps..., t_i) = i`), strictly equisatisfiable!

bool FoClausifier::emit_distinct_linear_int(std::span<const FoTermId> items,
                              const std::vector<FoTermId>& dep_vars) {
    if (items.size() < 2) return true;
    if (!th_.has_logic() || !th_.logic().is_arithmetic()) return false;
    Sort* int_s = th_.get_sort("Int");
    if (!int_s) return false;

    has_theory_ = true;
    res_.has_theory = true;
    res_.theory_ctx.src_theory = &th_;
    res_.theory_ctx.has_theory = true;

    FoSortId int_sid = get_or_add_sort(int_s, true);
    FoSortId item_sid = arena_.sort_of(items[0]);
    std::vector<FoSortId> arg_s;
    arg_s.reserve(dep_vars.size() + 1);
    for (FoTermId v : dep_vars) arg_s.push_back(var_sort(v));
    arg_s.push_back(item_sid);

    FoSymId dist_fn = arena_.add_sym("@fo_dist_" + std::to_string(sk_ctr_++),
                                     std::move(arg_s), int_sid,
                                     /*is_pred=*/false, /*is_skolem=*/true, /*is_ctor=*/false,
                                     /*is_theory=*/false, /*is_dt_builtin=*/false, /*is_aux_def=*/false);
    sync_theory_ctx_sym(dist_fn, nullptr, nullptr);

    std::vector<FoTermId> app_args;
    app_args.reserve(dep_vars.size() + 1);
    for (FoTermId v : dep_vars) app_args.push_back(v);
    app_args.push_back(kNullTerm);

    for (size_t i = 0; i < items.size(); ++i) {
        if (is_expired() || clause_limit_hit_) return false;
        app_args.back() = items[i];
        FoTermId lhs = arena_.mk_app(dist_fn, app_args);
        Term* num_t = th_.numeral(static_cast<int64_t>(i), int_s);
        FoTermId rhs = arena_.mk_const(get_or_add_const_sym(num_t));
        emit_clause({FoLit{true, true, lhs, rhs}});
        if (res_.trivially_unsat) return true;
    }
    return true;
}


bool FoClausifier::clausify_large_top_distinct(const ApplicationTerm* app) {
    std::vector<Term*> kept;
    kept.reserve(app->num_params());
    if (opts_.is_sine_filtered) {
        // In SInE mode, restrict giant `(distinct c_1 ... c_N)` to arguments referencing
        // active symbols seen in the selected assertions (100% UNSAT-sound with exact origin!).
        for (Term* p : app->parameters()) {
            if (term_mentions_known_sym(p)) kept.push_back(p);
        }
        if (kept.size() < app->num_params()) sat_incomplete_ = true;
        if (kept.size() < 2) return true;
    } else {
        kept.assign(app->parameters().begin(), app->parameters().end());
    }

    std::vector<FoTermId> univ_vars;
    std::unordered_map<TermVariable*, FoTermId> env;
    uint16_t next_var_idx = 0;
    std::vector<FoTermId> items;
    items.reserve(kept.size());
    for (Term* p : kept) {
        FoTermId ft = kNullTerm;
        if (!translate_term(p, univ_vars, next_var_idx, env, ft)) return false;
        items.push_back(ft);
    }

    if (items.size() <= 24) {
        for (size_t i = 0; i < items.size(); ++i) {
            for (size_t j = i + 1; j < items.size(); ++j) {
                emit_clause({FoLit{false, true, items[i], items[j]}});
                if (res_.trivially_unsat) return true;
                if (clause_limit_hit_) return false;
            }
        }
        return true;
    }

    if (emit_distinct_linear_int(items, {})) {
        return true;
    }

    // Pure UF fallback without Int: emit pairwise if it fits; otherwise keep only symbols
    // seen in other assertions (UNSAT-sound, marks `sat_incomplete_ = true`).
    const size_t n = items.size();
    const size_t pairs = (n * (n - 1)) / 2;
    if (res_.clauses.size() + pairs < kMaxClausifyClauses) {
        for (size_t i = 0; i < n; ++i) {
            for (size_t j = i + 1; j < n; ++j) {
                emit_clause({FoLit{false, true, items[i], items[j]}});
                if (res_.trivially_unsat) return true;
            }
        }
        return true;
    }
    // Filter to elements occurring elsewhere if full O(N^2) would exceed clause cap.
    std::vector<FoTermId> active_items;
    for (size_t i = 0; i < kept.size(); ++i) {
        if (term_mentions_known_sym(kept[i])) active_items.push_back(items[i]);
    }
    sat_incomplete_ = true;
    const size_t m = active_items.size();
    for (size_t i = 0; i < m; ++i) {
        for (size_t j = i + 1; j < m; ++j) {
            if (res_.clauses.size() + 256 >= kMaxClausifyClauses) return true;
            emit_clause({FoLit{false, true, active_items[i], active_items[j]}});
            if (res_.trivially_unsat) return true;
        }
    }
    return true;
}


void FoClausifier::emit_clause(std::vector<FoLit> lits) {
    if (res_.clauses.size() >= kMaxClausifyClauses) {
        clause_limit_hit_ = true;
        return;
    }
    if (normalize_clause_lits(arena_, lits)) return;
    if (lits.empty()) {
        mark_trivial_unsat();
        return;
    }
    if (proof_) {
        const uint32_t orig_idx = (current_origin_ != kNoOrigin) ? current_origin_ : kNoOriginIdx;
        res_.clause_proof_ids.push_back(proof_->record_axiom(lits, orig_idx));
    }
    res_.clauses.push_back(std::move(lits));
    if (current_origin_ != kNoOrigin) {
        res_.clause_origins.push_back(std::vector<uint32_t>{current_origin_});
    } else {
        res_.clause_origins.emplace_back();
    }
}

// If `t` at polarity `pol` is a top-level conjunction, extract its conjuncts (preserving `pol`).

bool FoClausifier::extract_top_conjuncts(Term* t, bool pol, std::vector<Term*>& out) {
    t = unwrap_annot(t);
    if (!t || !t->is_application()) return false;
    auto* app = t->as_app();
    const std::string_view nm = app->function()->name();
    if (pol) {
        if (nm == smtlib::AND && app->num_params() >= 2) {
            out.assign(app->parameters().begin(), app->parameters().end());
            return true;
        }
        if (nm == smtlib::NOT && app->num_params() == 1) {
            Term* inner = unwrap_annot(app->parameters()[0]);
            if (inner && inner->is_application()) {
                auto* iapp = inner->as_app();
                const std::string_view inm = iapp->function()->name();
                if (inm == smtlib::OR && iapp->num_params() >= 2) {
                    out.reserve(iapp->num_params());
                    for (Term* p : iapp->parameters()) out.push_back(th_.mk_not(p));
                    return true;
                }
                if (inm == smtlib::IMPLIES && iapp->num_params() == 2) {
                    out.push_back(iapp->parameters()[0]);
                    out.push_back(th_.mk_not(iapp->parameters()[1]));
                    return true;
                }
            }
        }
    } else {
        if (nm == smtlib::OR && app->num_params() >= 2) {
            out.assign(app->parameters().begin(), app->parameters().end());
            return true;
        }
        if (nm == smtlib::IMPLIES && app->num_params() == 2) {
            out.push_back(th_.mk_not(app->parameters()[0]));
            out.push_back(app->parameters()[1]);
            return true;
        }
        if (nm == smtlib::NOT && app->num_params() == 1) {
            Term* inner = unwrap_annot(app->parameters()[0]);
            if (inner && inner->is_application() &&
                inner->as_app()->function()->name() == smtlib::AND &&
                inner->as_app()->num_params() >= 2) {
                out.reserve(inner->as_app()->num_params());
                for (Term* p : inner->as_app()->parameters()) out.push_back(th_.mk_not(p));
                return true;
            }
        }
    }
    return false;
}


} // namespace detail

FoClausifyResult clausify_for_fo(Theory& th,
                                 std::span<Term* const> assertions,
                                 FoTermArena& arena,
                                 TimeoutHandler* timeout,
                                 FoClausifyOptions opts,
                                 FoProofRecorder* proof) {
    FoClausifyResult res;
    detail::FoClausifier cl(th, arena, res, timeout, opts, proof);
    if (!cl.run(assertions)) {
        res.eligible = false;
    }
    return res;
}


} // namespace helix::fo
