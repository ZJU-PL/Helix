#include "fo/fo_clausifier.hpp"

#include "fo/fo_arith.hpp"
#include "logic/function_symbol.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"

#include <algorithm>
#include <array>
#include <cmath>
#include <queue>
#include <unordered_map>
#include <unordered_set>

namespace helix::fo {

namespace {

inline Term* unwrap_annot(Term* t) noexcept {
    while (t && t->is_annotated()) t = t->as_annot()->subterm();
    return t;
}

bool is_theory_sort(const Sort* s) noexcept {
    if (!s) return false;
    const Sort* rs = s->real_sort();
    return rs->is_numeric_sort() || rs->is_bitvec_sort() || rs->is_array_sort();
}

bool is_fo_sort_supported(const Sort* s, int depth = 0) {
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

bool sort_mentions_theory(const Sort* s, int depth = 0) {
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

bool sort_mentions_inductive(const Sort* s, int depth = 0) noexcept {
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

class FoClausifier {
public:
    FoClausifier(Theory& th, FoTermArena& arena, FoClausifyResult& res,
                 TimeoutHandler* timeout, FoClausifyOptions opts, FoProofRecorder* proof)
        : th_(th), arena_(arena), res_(res), timeout_(timeout), opts_(opts), proof_(proof) {}

    bool run(std::span<Term* const> assertions) {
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

private:
    static constexpr uint32_t kNoOrigin = 0xFFFFFFFFu;
    static constexpr size_t kMaxClausifyClauses = 24000;

    bool is_expired() const noexcept {
        return timeout_ && timeout_->is_termination_requested();
    }

    bool should_expand_bool_quant(const QuantifiedFormula* q) const noexcept {
        if (bool_expand_budget_ == 0) return false;
        size_t n_bool = 0;
        for (TermVariable* v : q->variables()) {
            if (v->sort()->real_sort()->is_bool_sort()) ++n_bool;
        }
        return n_bool > 0 && n_bool <= 2;
    }

    void mark_trivial_unsat() {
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

    void sync_theory_ctx_sort(FoSortId id, Sort* rs) {
        if (!has_theory_ && !has_inductive_sort_) return;
        if (res_.theory_ctx.sort_to_helix.size() <= id) {
            res_.theory_ctx.sort_to_helix.resize(static_cast<size_t>(id) + 1, nullptr);
            res_.theory_ctx.sort_is_theory.resize(static_cast<size_t>(id) + 1, 0u);
        }
        res_.theory_ctx.sort_to_helix[id] = rs;
        res_.theory_ctx.sort_is_theory[id] = (rs && is_theory_sort(rs)) ? 1u : 0u;
    }

    void sync_theory_ctx_sym(FoSymId id, FunctionSymbol* fn, Term* cterm) {
        if (!has_theory_ && !has_inductive_sort_) return;
        if (res_.theory_ctx.sym_to_helix_fn.size() <= id) {
            res_.theory_ctx.sym_to_helix_fn.resize(static_cast<size_t>(id) + 1, nullptr);
            res_.theory_ctx.sym_to_helix_const.resize(static_cast<size_t>(id) + 1, nullptr);
        }
        res_.theory_ctx.sym_to_helix_fn[id] = fn;
        res_.theory_ctx.sym_to_helix_const[id] = cterm;
    }

    FoSortId get_bool_proxy_sort() {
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

    void emit_bool_proxy_axioms() {
        if (!has_bool_proxy_) return;
        FoTermId tt = arena_.mk_const(bool_true_sym_);
        FoTermId ff = arena_.mk_const(bool_false_sym_);
        emit_clause({FoLit{false, true, tt, ff}});
        FoTermId x = make_var(bool_proxy_sort_, 0);
        emit_clause({FoLit{true, true, x, tt}, FoLit{true, true, x, ff}});
    }

    FoSortId get_or_add_sort(Sort* s, bool as_arg_sort = false) {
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

    FoSymId get_or_add_sym(FunctionSymbol* fn, bool is_pred) {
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

    struct NumConstKey {
        FoSortId sort_id = 0;
        Rational val;
        bool operator==(const NumConstKey& o) const noexcept {
            return sort_id == o.sort_id && val == o.val;
        }
    };
    struct NumConstKeyHash {
        size_t operator()(const NumConstKey& k) const noexcept {
            return static_cast<size_t>(k.val.hash_code()) ^
                   (static_cast<size_t>(k.sort_id) * 0x9e3779b9u);
        }
    };

    FoSymId get_or_add_const_sym(Term* ct) {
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

    std::vector<FoTermId> collect_dep_vars(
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

    FoSymId make_skolem(const std::vector<FoTermId>& dep_vars, FoSortId ret_sort) {
        std::vector<FoSortId> arg_s;
        arg_s.reserve(dep_vars.size());
        for (FoTermId v : dep_vars) arg_s.push_back(var_sort(v));
        FoSymId id = arena_.add_sym("@fo_sk_" + std::to_string(sk_ctr_++),
                                    std::move(arg_s), ret_sort, false, true, false,
                                    /*is_theory=*/false, /*is_dt_builtin=*/false, /*is_aux_def=*/false);
        sync_theory_ctx_sym(id, nullptr, nullptr);
        return id;
    }

    FoSymId make_aux_pred(const std::vector<FoTermId>& dep_vars) {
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
    Term* miniscope(Term* f, bool pol, uint32_t depth) {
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

    Term* desugar_matches(Term* root) {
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

    bool check_eligible(const Term* root) {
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
    bool normalize_order_atom(const ApplicationTerm* app, bool pol, Term*& out_term, bool& out_pol) {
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

    static bool is_commutative_theory_op(const FunctionSymbol* fn) noexcept {
        if (!fn || !fn->is_intern() || fn->num_params() != 2) return false;
        const std::string_view nm = fn->name();
        return nm == "+" || nm == "*" || nm == "bvadd" || nm == "bvmul" ||
               nm == "bvand" || nm == "bvor" || nm == "bvxor";
    }

    FoTermId mk_comm_pair(FoSymId sid, FoTermId a, FoTermId b) {
        auto rank = [&](FoTermId x) noexcept -> std::pair<uint8_t, FoTermId> {
            if (is_var(x)) return {3u, x};
            if (arena_.is_ground(x)) return {arena_.arity_of(x) == 0 ? 0u : 1u, x};
            return {2u, x};
        };
        if (rank(b) < rank(a)) std::swap(a, b);
        std::array<FoTermId, 2> pair{a, b};
        return arena_.mk_app(sid, pair);
    }

    Term* binarize_chainable(const ApplicationTerm* app) {
        std::vector<Term*> conj;
        conj.reserve(app->num_params() - 1);
        FunctionSymbol* fn = app->function();
        for (size_t i = 0; i + 1 < app->num_params(); ++i) {
            conj.push_back(th_.term(fn, app->parameters()[i], app->parameters()[i + 1]));
        }
        return th_.mk_and(conj);
    }

    Term* binarize_implies(const ApplicationTerm* app) {
        const size_t n = app->num_params();
        Term* cur = app->parameters()[n - 1];
        for (size_t i = n - 1; i > 0; --i) {
            cur = th_.mk_implies(app->parameters()[i - 1], cur);
        }
        return cur;
    }

    Term* binarize_eq_chain(const ApplicationTerm* app) {
        std::vector<Term*> conj;
        conj.reserve(app->num_params() - 1);
        for (size_t i = 0; i + 1 < app->num_params(); ++i) {
            conj.push_back(th_.mk_eq(app->parameters()[i], app->parameters()[i + 1]));
        }
        return th_.mk_and(conj);
    }

    Term* binarize_xor(const ApplicationTerm* app) {
        Term* cur = app->parameters()[0];
        for (size_t i = 1; i < app->num_params(); ++i) {
            cur = th_.term(smtlib::XOR, std::array<Term*, 2>{cur, app->parameters()[i]});
        }
        return cur;
    }

    bool translate_term(Term* t,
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

    bool term_mentions_known_sym(const Term* root) const {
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
    bool emit_distinct_linear_int(std::span<const FoTermId> items,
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

    bool clausify_large_top_distinct(const ApplicationTerm* app) {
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

    void emit_clause(std::vector<FoLit> lits) {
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
    bool extract_top_conjuncts(Term* t, bool pol, std::vector<Term*>& out) {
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

    bool clausify_top(Term* f, bool pol,
                      std::vector<FoTermId>& univ_vars,
                      uint16_t& next_var_idx,
                      std::unordered_map<TermVariable*, FoTermId>& env,
                      uint32_t split_depth) {
        f = unwrap_annot(f);
        if (!f || is_expired() || clause_limit_hit_) return false;
        if (f == th_.true_term()) {
            if (!pol) mark_trivial_unsat();
            return true;
        }
        if (f == th_.false_term()) {
            if (pol) mark_trivial_unsat();
            return true;
        }
        if (f->is_application()) {
            auto* app = f->as_app();
            const std::string_view nm = app->function()->name();
            if (nm == smtlib::NOT && app->num_params() == 1) {
                return clausify_top(app->parameters()[0], !pol, univ_vars, next_var_idx, env, split_depth);
            }
            if (pol && nm == smtlib::AND) {
                for (Term* p : app->parameters()) {
                    if (!clausify_top(p, true, univ_vars, next_var_idx, env, split_depth)) return false;
                    if (res_.trivially_unsat) return true;
                }
                return true;
            }
            if (!pol && nm == smtlib::OR) {
                for (Term* p : app->parameters()) {
                    if (!clausify_top(p, false, univ_vars, next_var_idx, env, split_depth)) return false;
                    if (res_.trivially_unsat) return true;
                }
                return true;
            }
            // Small CNF distribution for `(or (and A B) (and C D))` (avoids Tseitin overhead on biconditionals!).
            // Strictly size-bounded so large Boogie/Why3 VCs go through linear Plaisted-Greenbaum Tseitin!
            if (((pol && nm == smtlib::OR) || (!pol && nm == smtlib::AND)) &&
                app->num_params() >= 2 && split_depth < 4 && term_size_le(f, 80)) {
                size_t prod = 1;
                int split_idx = -1;
                std::vector<Term*> best_conjs;
                for (size_t i = 0; i < app->num_params(); ++i) {
                    std::vector<Term*> cjs;
                    if (extract_top_conjuncts(app->parameters()[i], pol, cjs)) {
                        prod = std::min<size_t>(prod * cjs.size(), 100);
                        if (split_idx < 0) {
                            split_idx = static_cast<int>(i);
                            best_conjs = std::move(cjs);
                        }
                    }
                }
                if (split_idx >= 0 && prod <= 8 && best_conjs.size() <= 4) {
                    bool siblings_small = true;
                    for (size_t i = 0; i < app->num_params(); ++i) {
                        if (static_cast<int>(i) == split_idx) continue;
                        if (!term_size_le(app->parameters()[i], 20)) {
                            siblings_small = false;
                            break;
                        }
                    }
                    if (siblings_small) {
                        std::vector<Term*> new_args(app->parameters().begin(), app->parameters().end());
                        for (Term* cj : best_conjs) {
                            new_args[static_cast<size_t>(split_idx)] = cj;
                            Term* next_f = pol ? static_cast<Term*>(th_.mk_or(new_args))
                                               : static_cast<Term*>(th_.mk_and(new_args));
                            if (!clausify_top(next_f, pol, univ_vars, next_var_idx, env, split_depth + 1)) {
                                return false;
                            }
                            if (res_.trivially_unsat) return true;
                        }
                        return true;
                    }
                }
            }
            if (nm == smtlib::IMPLIES && app->num_params() > 2) {
                return clausify_top(binarize_implies(app), pol, univ_vars, next_var_idx, env, split_depth);
            }
            if (nm == smtlib::IMPLIES && app->num_params() == 2) {
                Term* a = unwrap_annot(app->parameters()[0]);
                Term* b = unwrap_annot(app->parameters()[1]);
                // Constant simplification (kills Isabelle's `(=> A false)` double-negation encoding!):
                if (b == th_.false_term()) return clausify_top(a, !pol, univ_vars, next_var_idx, env, split_depth);
                if (a == th_.true_term()) return clausify_top(b, pol, univ_vars, next_var_idx, env, split_depth);
                if (a == th_.false_term() || b == th_.true_term()) {
                    if (!pol) mark_trivial_unsat();
                    return true;
                }
                if (!pol) {
                    if (!clausify_top(a, true, univ_vars, next_var_idx, env, split_depth)) return false;
                    if (res_.trivially_unsat) return true;
                    return clausify_top(b, false, univ_vars, next_var_idx, env, split_depth);
                }
                // `pol == true`: split curried `(=> H1 (=> H2 ... C))` when `C` is conjunctive or `false`!
                if (split_depth < 4) {
                    std::vector<Term*> hyps{a};
                    Term* cons = b;
                    while (cons && cons->is_application() &&
                           cons->as_app()->function()->name() == smtlib::IMPLIES &&
                           cons->as_app()->num_params() == 2) {
                        hyps.push_back(unwrap_annot(cons->as_app()->parameters()[0]));
                        cons = unwrap_annot(cons->as_app()->parameters()[1]);
                    }
                    if (cons == th_.true_term()) return true;
                    if (cons == th_.false_term() && hyps.size() == 1) {
                        return clausify_top(hyps[0], false, univ_vars, next_var_idx, env, split_depth);
                    }
                    if (cons && cons->is_application() &&
                        cons->as_app()->function()->name() == smtlib::AND &&
                        hyps.size() <= 8) {
                        bool hyps_small = true;
                        for (Term* h : hyps) {
                            if (!term_size_le(h, 24)) { hyps_small = false; break; }
                        }
                        if (hyps_small) {
                            Term* h_all = hyps.size() == 1 ? hyps[0] : static_cast<Term*>(th_.mk_and(hyps));
                            for (Term* cp : cons->as_app()->parameters()) {
                                if (!clausify_top(th_.mk_implies(h_all, cp), true, univ_vars, next_var_idx, env, split_depth + 1))
                                    return false;
                                if (res_.trivially_unsat) return true;
                            }
                            return true;
                        }
                    }
                    // `(=> (or a1 a2) b)` -> `(=> a1 b) ∧ (=> a2 b)` (when small)
                    if (hyps.size() == 1 && a->is_application() &&
                        a->as_app()->function()->name() == smtlib::OR &&
                        a->as_app()->num_params() <= 4 && term_size_le(b, 24)) {
                        for (Term* ap : a->as_app()->parameters()) {
                            if (!clausify_top(th_.mk_implies(ap, b), true, univ_vars, next_var_idx, env, split_depth + 1))
                                return false;
                            if (res_.trivially_unsat) return true;
                        }
                        return true;
                    }
                }
            }
            if (app->function()->is_chainable() && app->num_params() > 2 && nm != smtlib::EQUALS) {
                return clausify_top(binarize_chainable(app), pol, univ_vars, next_var_idx, env, split_depth);
            }
            if (nm == smtlib::EQUALS && app->num_params() > 2) {
                return clausify_top(binarize_eq_chain(app), pol, univ_vars, next_var_idx, env, split_depth);
            }
            if (nm == smtlib::XOR && app->num_params() > 2) {
                return clausify_top(binarize_xor(app), pol, univ_vars, next_var_idx, env, split_depth);
            }
            // Direct top-level `ite` splitting on non-Bool equalities (`(= (ite c t1 t2) rhs)` ->
            // `(c => t1 = rhs) ∧ (¬c => t2 = rhs)`), avoiding `@fo_sk` indirection!
            if ((nm == smtlib::EQUALS || nm == smtlib::DISTINCT) && app->num_params() == 2 &&
                !app->parameters()[0]->sort()->real_sort()->is_bool_sort() && split_depth < 3) {
                Term* lhs = unwrap_annot(app->parameters()[0]);
                Term* rhs = unwrap_annot(app->parameters()[1]);
                const bool want_eq = (nm == smtlib::EQUALS) ? pol : !pol;
                auto is_ite_app = [](Term* x) noexcept {
                    return x && x->is_application() && x->as_app()->function()->is_intern() &&
                           x->as_app()->function()->name() == smtlib::ITE &&
                           x->as_app()->num_params() == 3;
                };
                if (is_ite_app(lhs) || is_ite_app(rhs)) {
                    const bool lhs_ite = is_ite_app(lhs);
                    auto* iapp = (lhs_ite ? lhs : rhs)->as_app();
                    Term* other = lhs_ite ? rhs : lhs;
                    Term* c = iapp->parameters()[0];
                    if (term_size_le(other, 24) && term_size_le(c, 32)) {
                        Term* t1 = iapp->parameters()[1];
                        Term* t2 = iapp->parameters()[2];
                        Term* eq1 = th_.mk_eq(lhs_ite ? t1 : other, lhs_ite ? other : t1);
                        Term* eq2 = th_.mk_eq(lhs_ite ? t2 : other, lhs_ite ? other : t2);
                        if (!want_eq) {
                            eq1 = th_.mk_not(eq1);
                            eq2 = th_.mk_not(eq2);
                        }
                        if (!clausify_top(th_.mk_implies(c, eq1), true, univ_vars, next_var_idx, env, split_depth + 1)) return false;
                        if (res_.trivially_unsat) return true;
                        return clausify_top(th_.mk_implies(th_.mk_not(c), eq2), true, univ_vars, next_var_idx, env, split_depth + 1);
                    }
                }
            }
            if ((nm == smtlib::EQUALS || nm == smtlib::DISTINCT) && app->num_params() == 2 &&
                app->parameters()[0]->sort()->real_sort()->is_bool_sort()) {
                Term* a = unwrap_annot(app->parameters()[0]);
                Term* b = unwrap_annot(app->parameters()[1]);
                const bool want_eq = (nm == smtlib::EQUALS) ? pol : !pol;
                if (a == th_.true_term()) return clausify_top(b, want_eq, univ_vars, next_var_idx, env, split_depth);
                if (b == th_.true_term()) return clausify_top(a, want_eq, univ_vars, next_var_idx, env, split_depth);
                if (a == th_.false_term()) return clausify_top(b, !want_eq, univ_vars, next_var_idx, env, split_depth);
                if (b == th_.false_term()) return clausify_top(a, !want_eq, univ_vars, next_var_idx, env, split_depth);
                if (split_depth < 3 && term_size_le(a, 24) && term_size_le(b, 24)) {
                    if (want_eq) {
                        if (!clausify_top(th_.mk_implies(a, b), true, univ_vars, next_var_idx, env, split_depth + 1)) return false;
                        if (res_.trivially_unsat) return true;
                        return clausify_top(th_.mk_implies(b, a), true, univ_vars, next_var_idx, env, split_depth + 1);
                    } else {
                        if (!clausify_top(th_.mk_or(a, b), true, univ_vars, next_var_idx, env, split_depth + 1)) return false;
                        if (res_.trivially_unsat) return true;
                        return clausify_top(th_.mk_or(th_.mk_not(a), th_.mk_not(b)), true, univ_vars, next_var_idx, env, split_depth + 1);
                    }
                }
            }
            if (nm == smtlib::XOR && app->num_params() == 2 && split_depth < 3 &&
                term_size_le(app->parameters()[0], 24) && term_size_le(app->parameters()[1], 24)) {
                Term* a = app->parameters()[0];
                Term* b = app->parameters()[1];
                if (pol) {
                    if (!clausify_top(th_.mk_or(a, b), true, univ_vars, next_var_idx, env, split_depth + 1)) return false;
                    if (res_.trivially_unsat) return true;
                    return clausify_top(th_.mk_or(th_.mk_not(a), th_.mk_not(b)), true, univ_vars, next_var_idx, env, split_depth + 1);
                } else {
                    if (!clausify_top(th_.mk_implies(a, b), true, univ_vars, next_var_idx, env, split_depth + 1)) return false;
                    if (res_.trivially_unsat) return true;
                    return clausify_top(th_.mk_implies(b, a), true, univ_vars, next_var_idx, env, split_depth + 1);
                }
            }
            if (nm == smtlib::ITE && app->num_params() == 3 && split_depth < 3 &&
                term_size_le(app->parameters()[0], 24)) {
                Term* c = app->parameters()[0];
                Term* t1 = app->parameters()[1];
                Term* t2 = app->parameters()[2];
                if (pol) {
                    if (!clausify_top(th_.mk_implies(c, t1), true, univ_vars, next_var_idx, env, split_depth + 1)) return false;
                    if (res_.trivially_unsat) return true;
                    return clausify_top(th_.mk_implies(th_.mk_not(c), t2), true, univ_vars, next_var_idx, env, split_depth + 1);
                } else {
                    if (!clausify_top(th_.mk_implies(c, th_.mk_not(t1)), true, univ_vars, next_var_idx, env, split_depth + 1)) return false;
                    if (res_.trivially_unsat) return true;
                    return clausify_top(th_.mk_implies(th_.mk_not(c), th_.mk_not(t2)), true, univ_vars, next_var_idx, env, split_depth + 1);
                }
            }
            if (pol && nm == smtlib::DISTINCT && app->num_params() >= 2 &&
                !app->parameters()[0]->sort()->real_sort()->is_bool_sort()) {
                if (app->num_params() > 24) {
                    std::vector<FoTermId> items;
                    items.reserve(app->num_params());
                    for (Term* p : app->parameters()) {
                        FoTermId ft = kNullTerm;
                        if (!translate_term(p, univ_vars, next_var_idx, env, ft)) return false;
                        items.push_back(ft);
                    }
                    auto deps = collect_dep_vars(app, univ_vars, env);
                    if (emit_distinct_linear_int(items, deps)) return true;
                }
                for (size_t i = 0; i < app->num_params(); ++i) {
                    for (size_t j = i + 1; j < app->num_params(); ++j) {
                        if (!clausify_top(th_.mk_eq(app->parameters()[i], app->parameters()[j]),
                                          false, univ_vars, next_var_idx, env, split_depth))
                            return false;
                    }
                }
                return true;
            }
        }
        if (f->is_quantified()) {
            auto* q = f->as_quant();
            if (should_expand_bool_quant(q)) {
                for (size_t vi = 0; vi < q->variables().size(); ++vi) {
                    if (q->variables()[vi]->sort()->real_sort()->is_bool_sort()) {
                        --bool_expand_budget_;
                        TermVariable* bv = q->variables()[vi];
                        std::vector<TermVariable*> rest;
                        for (size_t j = 0; j < q->variables().size(); ++j)
                            if (j != vi) rest.push_back(q->variables()[j]);
                        auto sub_fn = [&](Term* val) -> Term* {
                            std::unordered_map<TermVariable*, Term*> sm{{bv, val}};
                            Term* sub = substitute_term(th_, q->subformula(), sm);
                            return rest.empty() ? sub : static_cast<Term*>(th_.quantified_formula(q->quantifier(), rest, sub));
                        };
                        Term* exp = q->is_forall() ? th_.mk_and(sub_fn(th_.true_term()), sub_fn(th_.false_term()))
                                                   : th_.mk_or(sub_fn(th_.true_term()), sub_fn(th_.false_term()));
                        return clausify_top(exp, pol, univ_vars, next_var_idx, env, split_depth);
                    }
                }
            }
            const bool is_univ = (q->is_forall() == pol);
            size_t saved_n = univ_vars.size();
            std::vector<std::pair<TermVariable*, std::pair<bool, FoTermId>>> saved;
            std::vector<FoTermId> sk_deps;
            if (!is_univ) {
                sk_deps = collect_dep_vars(q, univ_vars, env);
            }
            for (TermVariable* v : q->variables()) {
                FoSortId sid = get_or_add_sort(v->sort(), true);
                FoTermId mapped = kNullTerm;
                if (is_univ) {
                    mapped = make_var(sid, next_var_idx++);
                    univ_vars.push_back(mapped);
                } else {
                    FoSymId sk = make_skolem(sk_deps, sid);
                    mapped = arena_.mk_app(sk, sk_deps);
                }
                auto it = env.find(v);
                saved.emplace_back(v, it == env.end() ? std::make_pair(false, kNullTerm)
                                                      : std::make_pair(true, it->second));
                env[v] = mapped;
            }
            bool ok = clausify_top(q->subformula(), pol, univ_vars, next_var_idx, env, split_depth);
            univ_vars.resize(saved_n);
            for (const auto& [k, pr] : saved) {
                if (pr.first) env[k] = pr.second;
                else env.erase(k);
            }
            return ok;
        }

        std::vector<FoLit> lits;
        bool taut = false;
        if (!collect_disj(f, pol, lits, univ_vars, next_var_idx, env, taut)) return false;
        if (!taut) emit_clause(std::move(lits));
        return true;
    }

    bool introduce_tseitin(Term* f, bool pol,
                           std::vector<FoLit>& out_lits,
                           std::vector<FoTermId>& univ_vars,
                           uint16_t& next_var_idx,
                           std::unordered_map<TermVariable*, FoTermId>& env) {
        auto deps = collect_dep_vars(f, univ_vars, env);
        FoSymId pid = make_aux_pred(deps);
        FoTermId patom = arena_.mk_app(pid, deps);
        out_lits.push_back(FoLit{true, false, patom, kNullTerm});
        FoLit guard{false, false, patom, kNullTerm};
        return clausify_guarded(guard, f, pol, univ_vars, next_var_idx, env, /*split_depth=*/0);
    }

    bool clausify_guarded(const FoLit& guard, Term* f, bool pol,
                          std::vector<FoTermId>& univ_vars,
                          uint16_t& next_var_idx,
                          std::unordered_map<TermVariable*, FoTermId>& env,
                          uint32_t split_depth) {
        f = unwrap_annot(f);
        if (!f || is_expired() || clause_limit_hit_) return false;
        if (f == th_.true_term()) {
            if (!pol) emit_clause({guard});
            return true;
        }
        if (f == th_.false_term()) {
            if (pol) emit_clause({guard});
            return true;
        }
        if (f->is_application()) {
            auto* app = f->as_app();
            const std::string_view nm = app->function()->name();
            if (nm == smtlib::NOT && app->num_params() == 1) {
                return clausify_guarded(guard, app->parameters()[0], !pol, univ_vars, next_var_idx, env, split_depth);
            }
            if (pol && nm == smtlib::AND) {
                for (Term* p : app->parameters())
                    if (!clausify_guarded(guard, p, true, univ_vars, next_var_idx, env, split_depth)) return false;
                return true;
            }
            if (!pol && nm == smtlib::OR) {
                for (Term* p : app->parameters())
                    if (!clausify_guarded(guard, p, false, univ_vars, next_var_idx, env, split_depth)) return false;
                return true;
            }
            // Small CNF distribution inside guarded formulas (strictly size-bounded!).
            if (((pol && nm == smtlib::OR) || (!pol && nm == smtlib::AND)) &&
                app->num_params() >= 2 && split_depth < 2 && term_size_le(f, 40)) {
                size_t prod = 1;
                int split_idx = -1;
                std::vector<Term*> best_conjs;
                for (size_t i = 0; i < app->num_params(); ++i) {
                    std::vector<Term*> cjs;
                    if (extract_top_conjuncts(app->parameters()[i], pol, cjs)) {
                        prod = std::min<size_t>(prod * cjs.size(), 100);
                        if (split_idx < 0) {
                            split_idx = static_cast<int>(i);
                            best_conjs = std::move(cjs);
                        }
                    }
                }
                if (split_idx >= 0 && prod <= 4 && best_conjs.size() <= 4) {
                    std::vector<Term*> new_args(app->parameters().begin(), app->parameters().end());
                    for (Term* cj : best_conjs) {
                        new_args[static_cast<size_t>(split_idx)] = cj;
                        Term* next_f = pol ? static_cast<Term*>(th_.mk_or(new_args))
                                           : static_cast<Term*>(th_.mk_and(new_args));
                        if (!clausify_guarded(guard, next_f, pol, univ_vars, next_var_idx, env, split_depth + 1)) {
                            return false;
                        }
                        if (res_.trivially_unsat) return true;
                    }
                    return true;
                }
            }
            if (nm == smtlib::IMPLIES && app->num_params() > 2) {
                return clausify_guarded(guard, binarize_implies(app), pol, univ_vars, next_var_idx, env, split_depth);
            }
            if (nm == smtlib::IMPLIES && app->num_params() == 2) {
                Term* a = unwrap_annot(app->parameters()[0]);
                Term* b = unwrap_annot(app->parameters()[1]);
                if (b == th_.false_term()) return clausify_guarded(guard, a, !pol, univ_vars, next_var_idx, env, split_depth);
                if (a == th_.true_term()) return clausify_guarded(guard, b, pol, univ_vars, next_var_idx, env, split_depth);
                if (a == th_.false_term() || b == th_.true_term()) {
                    if (!pol) emit_clause({guard});
                    return true;
                }
                if (!pol) {
                    if (!clausify_guarded(guard, a, true, univ_vars, next_var_idx, env, split_depth)) return false;
                    return clausify_guarded(guard, b, false, univ_vars, next_var_idx, env, split_depth);
                }
                if (split_depth < 2 && b->is_application() && b->as_app()->function()->name() == smtlib::AND &&
                    term_size_le(a, 20)) {
                    for (Term* bp : b->as_app()->parameters()) {
                        if (!clausify_guarded(guard, th_.mk_implies(a, bp), true, univ_vars, next_var_idx, env, split_depth + 1))
                            return false;
                    }
                    return true;
                }
            }
            if (app->function()->is_chainable() && app->num_params() > 2 && nm != smtlib::EQUALS) {
                return clausify_guarded(guard, binarize_chainable(app), pol, univ_vars, next_var_idx, env, split_depth);
            }
            if (nm == smtlib::EQUALS && app->num_params() > 2) {
                return clausify_guarded(guard, binarize_eq_chain(app), pol, univ_vars, next_var_idx, env, split_depth);
            }
            if (nm == smtlib::XOR && app->num_params() > 2) {
                return clausify_guarded(guard, binarize_xor(app), pol, univ_vars, next_var_idx, env, split_depth);
            }
            if ((nm == smtlib::EQUALS || nm == smtlib::DISTINCT) && app->num_params() == 2 &&
                !app->parameters()[0]->sort()->real_sort()->is_bool_sort() && split_depth < 2) {
                Term* lhs = unwrap_annot(app->parameters()[0]);
                Term* rhs = unwrap_annot(app->parameters()[1]);
                const bool want_eq = (nm == smtlib::EQUALS) ? pol : !pol;
                auto is_ite_app = [](Term* x) noexcept {
                    return x && x->is_application() && x->as_app()->function()->is_intern() &&
                           x->as_app()->function()->name() == smtlib::ITE &&
                           x->as_app()->num_params() == 3;
                };
                if (is_ite_app(lhs) || is_ite_app(rhs)) {
                    const bool lhs_ite = is_ite_app(lhs);
                    auto* iapp = (lhs_ite ? lhs : rhs)->as_app();
                    Term* other = lhs_ite ? rhs : lhs;
                    Term* c = iapp->parameters()[0];
                    if (term_size_le(other, 20) && term_size_le(c, 24)) {
                        Term* t1 = iapp->parameters()[1];
                        Term* t2 = iapp->parameters()[2];
                        Term* eq1 = th_.mk_eq(lhs_ite ? t1 : other, lhs_ite ? other : t1);
                        Term* eq2 = th_.mk_eq(lhs_ite ? t2 : other, lhs_ite ? other : t2);
                        if (!want_eq) {
                            eq1 = th_.mk_not(eq1);
                            eq2 = th_.mk_not(eq2);
                        }
                        if (!clausify_guarded(guard, th_.mk_implies(c, eq1), true, univ_vars, next_var_idx, env, split_depth + 1)) return false;
                        return clausify_guarded(guard, th_.mk_implies(th_.mk_not(c), eq2), true, univ_vars, next_var_idx, env, split_depth + 1);
                    }
                }
            }
            if ((nm == smtlib::EQUALS || nm == smtlib::DISTINCT) && app->num_params() == 2 &&
                app->parameters()[0]->sort()->real_sort()->is_bool_sort()) {
                Term* a = unwrap_annot(app->parameters()[0]);
                Term* b = unwrap_annot(app->parameters()[1]);
                const bool want_eq = (nm == smtlib::EQUALS) ? pol : !pol;
                if (a == th_.true_term()) return clausify_guarded(guard, b, want_eq, univ_vars, next_var_idx, env, split_depth);
                if (b == th_.true_term()) return clausify_guarded(guard, a, want_eq, univ_vars, next_var_idx, env, split_depth);
                if (a == th_.false_term()) return clausify_guarded(guard, b, !want_eq, univ_vars, next_var_idx, env, split_depth);
                if (b == th_.false_term()) return clausify_guarded(guard, a, !want_eq, univ_vars, next_var_idx, env, split_depth);
                if (split_depth < 2 && term_size_le(a, 20) && term_size_le(b, 20)) {
                    if (want_eq) {
                        if (!clausify_guarded(guard, th_.mk_implies(a, b), true, univ_vars, next_var_idx, env, split_depth + 1)) return false;
                        return clausify_guarded(guard, th_.mk_implies(b, a), true, univ_vars, next_var_idx, env, split_depth + 1);
                    } else {
                        if (!clausify_guarded(guard, th_.mk_or(a, b), true, univ_vars, next_var_idx, env, split_depth + 1)) return false;
                        return clausify_guarded(guard, th_.mk_or(th_.mk_not(a), th_.mk_not(b)), true, univ_vars, next_var_idx, env, split_depth + 1);
                    }
                }
            }
            if (nm == smtlib::ITE && app->num_params() == 3 && split_depth < 2 &&
                term_size_le(app->parameters()[0], 20)) {
                Term* c = app->parameters()[0];
                Term* t1 = app->parameters()[1];
                Term* t2 = app->parameters()[2];
                if (pol) {
                    if (!clausify_guarded(guard, th_.mk_implies(c, t1), true, univ_vars, next_var_idx, env, split_depth + 1)) return false;
                    return clausify_guarded(guard, th_.mk_implies(th_.mk_not(c), t2), true, univ_vars, next_var_idx, env, split_depth + 1);
                } else {
                    if (!clausify_guarded(guard, th_.mk_implies(c, th_.mk_not(t1)), true, univ_vars, next_var_idx, env, split_depth + 1)) return false;
                    return clausify_guarded(guard, th_.mk_implies(th_.mk_not(c), th_.mk_not(t2)), true, univ_vars, next_var_idx, env, split_depth + 1);
                }
            }
        }
        if (f->is_quantified()) {
            auto* q = f->as_quant();
            if (should_expand_bool_quant(q)) {
                for (size_t vi = 0; vi < q->variables().size(); ++vi) {
                    if (q->variables()[vi]->sort()->real_sort()->is_bool_sort()) {
                        --bool_expand_budget_;
                        TermVariable* bv = q->variables()[vi];
                        std::vector<TermVariable*> rest;
                        for (size_t j = 0; j < q->variables().size(); ++j)
                            if (j != vi) rest.push_back(q->variables()[j]);
                        auto sub_fn = [&](Term* val) -> Term* {
                            std::unordered_map<TermVariable*, Term*> sm{{bv, val}};
                            Term* sub = substitute_term(th_, q->subformula(), sm);
                            return rest.empty() ? sub : static_cast<Term*>(th_.quantified_formula(q->quantifier(), rest, sub));
                        };
                        Term* exp = q->is_forall() ? th_.mk_and(sub_fn(th_.true_term()), sub_fn(th_.false_term()))
                                                   : th_.mk_or(sub_fn(th_.true_term()), sub_fn(th_.false_term()));
                        return clausify_guarded(guard, exp, pol, univ_vars, next_var_idx, env, split_depth);
                    }
                }
            }
            const bool is_univ = (q->is_forall() == pol);
            size_t saved_n = univ_vars.size();
            std::vector<std::pair<TermVariable*, std::pair<bool, FoTermId>>> saved;
            std::vector<FoTermId> sk_deps;
            if (!is_univ) {
                sk_deps = collect_dep_vars(q, univ_vars, env);
            }
            for (TermVariable* v : q->variables()) {
                FoSortId sid = get_or_add_sort(v->sort(), true);
                FoTermId mapped = kNullTerm;
                if (is_univ) {
                    mapped = make_var(sid, next_var_idx++);
                    univ_vars.push_back(mapped);
                } else {
                    FoSymId sk = make_skolem(sk_deps, sid);
                    mapped = arena_.mk_app(sk, sk_deps);
                }
                auto it = env.find(v);
                saved.emplace_back(v, it == env.end() ? std::make_pair(false, kNullTerm)
                                                      : std::make_pair(true, it->second));
                env[v] = mapped;
            }
            bool ok = clausify_guarded(guard, q->subformula(), pol, univ_vars, next_var_idx, env, split_depth);
            univ_vars.resize(saved_n);
            for (const auto& [k, pr] : saved) {
                if (pr.first) env[k] = pr.second;
                else env.erase(k);
            }
            return ok;
        }

        std::vector<FoLit> lits{guard};
        bool taut = false;
        if (!collect_disj(f, pol, lits, univ_vars, next_var_idx, env, taut)) return false;
        if (!taut) emit_clause(std::move(lits));
        return true;
    }

    bool collect_disj(Term* f, bool pol,
                      std::vector<FoLit>& lits,
                      std::vector<FoTermId>& univ_vars,
                      uint16_t& next_var_idx,
                      std::unordered_map<TermVariable*, FoTermId>& env,
                      bool& taut) {
        f = unwrap_annot(f);
        if (!f || is_expired() || clause_limit_hit_) return false;
        if (f == th_.true_term()) { if (pol) taut = true; return true; }
        if (f == th_.false_term()) { if (!pol) taut = true; return true; }
        if (f->is_application()) {
            auto* app = f->as_app();
            FunctionSymbol* fn = app->function();
            const std::string_view nm = fn->name();
            if (nm == smtlib::NOT && app->num_params() == 1) {
                return collect_disj(app->parameters()[0], !pol, lits, univ_vars, next_var_idx, env, taut);
            }
            if (pol && nm == smtlib::OR) {
                for (Term* p : app->parameters()) {
                    if (!collect_disj(p, true, lits, univ_vars, next_var_idx, env, taut)) return false;
                    if (taut) return true;
                }
                return true;
            }
            if (!pol && nm == smtlib::AND) {
                for (Term* p : app->parameters()) {
                    if (!collect_disj(p, false, lits, univ_vars, next_var_idx, env, taut)) return false;
                    if (taut) return true;
                }
                return true;
            }
            if (nm == smtlib::IMPLIES && app->num_params() > 2) {
                return collect_disj(binarize_implies(app), pol, lits, univ_vars, next_var_idx, env, taut);
            }
            if (nm == smtlib::IMPLIES && app->num_params() == 2) {
                Term* a = unwrap_annot(app->parameters()[0]);
                Term* b = unwrap_annot(app->parameters()[1]);
                if (b == th_.false_term()) {
                    return collect_disj(a, !pol, lits, univ_vars, next_var_idx, env, taut);
                }
                if (a == th_.true_term()) {
                    return collect_disj(b, pol, lits, univ_vars, next_var_idx, env, taut);
                }
                if (a == th_.false_term() || b == th_.true_term()) {
                    if (pol) taut = true;
                    return true;
                }
                if (pol) {
                    if (!collect_disj(a, false, lits, univ_vars, next_var_idx, env, taut)) return false;
                    if (taut) return true;
                    return collect_disj(b, true, lits, univ_vars, next_var_idx, env, taut);
                }
                return introduce_tseitin(f, pol, lits, univ_vars, next_var_idx, env);
            }
            if (fn->is_chainable() && app->num_params() > 2 && nm != smtlib::EQUALS) {
                return collect_disj(binarize_chainable(app), pol, lits, univ_vars, next_var_idx, env, taut);
            }
            {
                Term* norm_t = nullptr;
                bool norm_pol = pol;
                if (normalize_order_atom(app, pol, norm_t, norm_pol)) {
                    return collect_disj(norm_t, norm_pol, lits, univ_vars, next_var_idx, env, taut);
                }
            }
            if (nm == smtlib::EQUALS && app->num_params() > 2) {
                return collect_disj(binarize_eq_chain(app), pol, lits, univ_vars, next_var_idx, env, taut);
            }
            if (nm == smtlib::XOR && app->num_params() > 2) {
                return collect_disj(binarize_xor(app), pol, lits, univ_vars, next_var_idx, env, taut);
            }
            if ((nm == smtlib::EQUALS || nm == smtlib::DISTINCT) && app->num_params() == 2) {
                if (app->parameters()[0]->sort()->real_sort()->is_bool_sort()) {
                    Term* a = unwrap_annot(app->parameters()[0]);
                    Term* b = unwrap_annot(app->parameters()[1]);
                    const bool want_eq = (nm == smtlib::EQUALS) ? pol : !pol;
                    if (a == th_.true_term()) return collect_disj(b, want_eq, lits, univ_vars, next_var_idx, env, taut);
                    if (b == th_.true_term()) return collect_disj(a, want_eq, lits, univ_vars, next_var_idx, env, taut);
                    if (a == th_.false_term()) return collect_disj(b, !want_eq, lits, univ_vars, next_var_idx, env, taut);
                    if (b == th_.false_term()) return collect_disj(a, !want_eq, lits, univ_vars, next_var_idx, env, taut);
                    Term* exp = want_eq ? th_.mk_and(th_.mk_implies(a, b), th_.mk_implies(b, a))
                                        : th_.mk_and(th_.mk_or(a, b), th_.mk_or(th_.mk_not(a), th_.mk_not(b)));
                    return introduce_tseitin(exp, true, lits, univ_vars, next_var_idx, env);
                }
                FoTermId lt = kNullTerm, rt = kNullTerm;
                if (!translate_term(app->parameters()[0], univ_vars, next_var_idx, env, lt)) return false;
                if (!translate_term(app->parameters()[1], univ_vars, next_var_idx, env, rt)) return false;
                lits.push_back(FoLit{(nm == smtlib::EQUALS) ? pol : !pol, true, lt, rt});
                return true;
            }
            if (nm == smtlib::DISTINCT && app->num_params() > 2) {
                if (app->parameters()[0]->sort()->real_sort()->is_bool_sort()) {
                    if (!pol) taut = true;
                    return true;
                }
                if (!pol) {
                    for (size_t i = 0; i < app->num_params(); ++i) {
                        for (size_t j = i + 1; j < app->num_params(); ++j) {
                            FoTermId lt = kNullTerm, rt = kNullTerm;
                            if (!translate_term(app->parameters()[i], univ_vars, next_var_idx, env, lt)) return false;
                            if (!translate_term(app->parameters()[j], univ_vars, next_var_idx, env, rt)) return false;
                            lits.push_back(FoLit{true, true, lt, rt});
                        }
                    }
                    return true;
                }
                std::vector<Term*> pairs;
                for (size_t i = 0; i < app->num_params(); ++i)
                    for (size_t j = i + 1; j < app->num_params(); ++j)
                        pairs.push_back(th_.mk_not(th_.mk_eq(app->parameters()[i], app->parameters()[j])));
                return introduce_tseitin(th_.mk_and(pairs), true, lits, univ_vars, next_var_idx, env);
            }
            if (nm == smtlib::XOR && app->num_params() == 2) {
                Term* a = app->parameters()[0];
                Term* b = app->parameters()[1];
                Term* exp = pol ? th_.mk_and(th_.mk_or(a, b), th_.mk_or(th_.mk_not(a), th_.mk_not(b)))
                                : th_.mk_and(th_.mk_implies(a, b), th_.mk_implies(b, a));
                return introduce_tseitin(exp, true, lits, univ_vars, next_var_idx, env);
            }
            if (nm == smtlib::ITE && app->num_params() == 3) {
                Term* c = app->parameters()[0];
                Term* t1 = app->parameters()[1];
                Term* t2 = app->parameters()[2];
                Term* exp = th_.mk_and(th_.mk_implies(c, t1), th_.mk_implies(th_.mk_not(c), t2));
                return introduce_tseitin(exp, pol, lits, univ_vars, next_var_idx, env);
            }
            if (nm == smtlib::AND || nm == smtlib::OR || nm == smtlib::IMPLIES) {
                return introduce_tseitin(f, pol, lits, univ_vars, next_var_idx, env);
            }
            if (!fn->is_intern() || fn->is_tester() || fn->is_selector() ||
                (fn->is_intern() && app->num_params() == fn->num_params() &&
                 nm != "true" && nm != "false" && nm != smtlib::NOT &&
                 nm != smtlib::AND && nm != smtlib::OR && nm != smtlib::IMPLIES &&
                 nm != smtlib::XOR && nm != smtlib::EQUALS && nm != smtlib::DISTINCT &&
                 nm != smtlib::ITE)) {
                FoSymId pid = get_or_add_sym(fn, /*is_pred=*/true);
                std::vector<FoTermId> args;
                args.reserve(app->num_params());
                for (Term* p : app->parameters()) {
                    FoTermId a = kNullTerm;
                    if (!translate_term(p, univ_vars, next_var_idx, env, a)) return false;
                    args.push_back(a);
                }
                lits.push_back(FoLit{pol, false, arena_.mk_app(pid, args), kNullTerm});
                return true;
            }
            return false;
        }
        if (f->is_variable() && f->sort()->real_sort()->is_bool_sort()) {
            auto it = env.find(f->as_var());
            if (it == env.end()) return false;
            get_bool_proxy_sort();
            FoTermId tt = arena_.mk_const(bool_true_sym_);
            lits.push_back(FoLit{pol, true, it->second, tt});
            return true;
        }
        if (f->is_quantified()) {
            // Pull quantifiers directly out of disjunctions (eliminating unnecessary Tseitin defs!):
            //   - `P ∨ (∀x. Q(x))`  <=> `∀x. (P ∨ Q(x))` (fresh `x` via monotonic `next_var_idx`)
            //   - `P ∨ (∃x. Q(x))`  <=> `∃x. (P ∨ Q(x))` (Skolemized on minimal free `univ_vars`)
            auto* q = f->as_quant();
            if (should_expand_bool_quant(q)) {
                for (size_t vi = 0; vi < q->variables().size(); ++vi) {
                    if (q->variables()[vi]->sort()->real_sort()->is_bool_sort()) {
                        --bool_expand_budget_;
                        TermVariable* bv = q->variables()[vi];
                        std::vector<TermVariable*> rest;
                        for (size_t j = 0; j < q->variables().size(); ++j)
                            if (j != vi) rest.push_back(q->variables()[j]);
                        auto sub_fn = [&](Term* val) -> Term* {
                            std::unordered_map<TermVariable*, Term*> sm{{bv, val}};
                            Term* sub = substitute_term(th_, q->subformula(), sm);
                            return rest.empty() ? sub : static_cast<Term*>(th_.quantified_formula(q->quantifier(), rest, sub));
                        };
                        Term* exp = q->is_forall() ? th_.mk_and(sub_fn(th_.true_term()), sub_fn(th_.false_term()))
                                                   : th_.mk_or(sub_fn(th_.true_term()), sub_fn(th_.false_term()));
                        return collect_disj(exp, pol, lits, univ_vars, next_var_idx, env, taut);
                    }
                }
            }
            const bool is_univ = (q->is_forall() == pol);
            size_t saved_n = univ_vars.size();
            std::vector<std::pair<TermVariable*, std::pair<bool, FoTermId>>> saved;
            std::vector<FoTermId> sk_deps;
            if (!is_univ) {
                sk_deps = collect_dep_vars(q, univ_vars, env);
            }
            for (TermVariable* v : q->variables()) {
                FoSortId sid = get_or_add_sort(v->sort(), true);
                FoTermId mapped = kNullTerm;
                if (is_univ) {
                    mapped = make_var(sid, next_var_idx++);
                    univ_vars.push_back(mapped);
                } else {
                    FoSymId sk = make_skolem(sk_deps, sid);
                    mapped = arena_.mk_app(sk, sk_deps);
                }
                auto it = env.find(v);
                saved.emplace_back(v, it == env.end() ? std::make_pair(false, kNullTerm)
                                                      : std::make_pair(true, it->second));
                env[v] = mapped;
            }
            bool ok = collect_disj(q->subformula(), pol, lits, univ_vars, next_var_idx, env, taut);
            univ_vars.resize(saved_n);
            for (const auto& [k, pr] : saved) {
                if (pr.first) env[k] = pr.second;
                else env.erase(k);
            }
            return ok;
        }
        return false;
    }

    void emit_dt_axioms() {
        std::unordered_set<Sort*> done;
        const bool small_problem = (res_.clauses.size() < 120);
        for (size_t dti = 0; dti < seen_dt_sorts_.size(); ++dti) {
            Sort* rs = seen_dt_sorts_[dti];
            if (!done.insert(rs).second) continue;
            SortSymbol* sym = rs->symbol();
            auto dt_args = rs->args();
            const auto& ctors = sym->dt_constructors();
            const size_t nc = ctors.size();
            if (nc == 0 || nc > 16) continue;

            const FoSortId dt_sort_id = get_or_add_sort(rs, true);
            std::vector<FoSymId> ctor_syms(nc);
            std::vector<std::vector<FoSortId>> ctor_arg_sorts(nc);
            bool all_ok = true;
            for (size_t ci = 0; ci < nc; ++ci) {
                FunctionSymbol* cfn = th_.instantiate_dt_constructor(sym, ci, dt_args);
                for (Sort* ps : cfn->param_sorts()) {
                    if (!is_fo_sort_supported(ps)) {
                        all_ok = false;
                        break;
                    }
                }
                if (!all_ok) break;
                ctor_syms[ci] = get_or_add_sym(cfn, false);
                ctor_arg_sorts[ci] = arena_.sym_info(ctor_syms[ci]).arg_sorts;
            }
            if (!all_ok) continue;

            // 1. Constructor distinctness: `C_i(x) != C_j(y)` for i < j
            for (size_t i = 0; i < nc; ++i) {
                for (size_t j = i + 1; j < nc; ++j) {
                    uint16_t vc = 0;
                    std::vector<FoTermId> xi, xj;
                    for (FoSortId s : ctor_arg_sorts[i]) xi.push_back(make_var(s, vc++));
                    for (FoSortId s : ctor_arg_sorts[j]) xj.push_back(make_var(s, vc++));
                    FoTermId ti = arena_.mk_app(ctor_syms[i], xi);
                    FoTermId tj = arena_.mk_app(ctor_syms[j], xj);
                    emit_clause({FoLit{false, true, ti, tj}});
                }
            }

            // 2. Constructor injectivity & 1-step acyclicity
            for (size_t i = 0; i < nc; ++i) {
                const size_t ar = ctor_arg_sorts[i].size();
                if (ar == 0) continue;
                uint16_t vc = 0;
                std::vector<FoTermId> x, y;
                for (FoSortId s : ctor_arg_sorts[i]) x.push_back(make_var(s, vc++));
                for (FoSortId s : ctor_arg_sorts[i]) y.push_back(make_var(s, vc++));
                FoTermId tx = arena_.mk_app(ctor_syms[i], x);
                FoTermId ty = arena_.mk_app(ctor_syms[i], y);
                for (size_t m = 0; m < ar; ++m) {
                    emit_clause({FoLit{false, true, tx, ty}, FoLit{true, true, x[m], y[m]}});
                }
                for (size_t m = 0; m < ar; ++m) {
                    if (ctor_arg_sorts[i][m] == dt_sort_id) {
                        emit_clause({FoLit{false, true, x[m], tx}});
                    }
                }
            }

            // 3. Selector & tester laws for symbols referenced in the problem.
            bool any_tester_used = false;
            bool any_selector_used = false;
            std::vector<FoSymId> tester_syms(nc, UINT32_MAX);
            std::vector<std::vector<FoSymId>> sel_syms(nc);
            std::vector<bool> ctor_sels_non_bool(nc, true);
            for (size_t i = 0; i < nc; ++i) {
                uint16_t vc = 0;
                std::vector<FoTermId> x;
                for (FoSortId s : ctor_arg_sorts[i]) x.push_back(make_var(s, vc++));
                FoTermId tx = arena_.mk_app(ctor_syms[i], x);

                sel_syms[i].assign(ctors[i].selectors.size(), UINT32_MAX);
                for (size_t m = 0; m < ctors[i].selectors.size(); ++m) {
                    FunctionSymbol* sfn = th_.instantiate_dt_selector(sym, i, m, dt_args);
                    if (sfn->return_sort()->real_sort()->is_bool_sort()) {
                        ctor_sels_non_bool[i] = false;
                    }
                    auto sit = sym_map_.find(sfn);
                    if (sit != sym_map_.end()) {
                        any_selector_used = true;
                        sel_syms[i][m] = sit->second;
                        if (arena_.sym_info(sit->second).is_pred) {
                            FoTermId sel_atom = arena_.mk_app(sit->second, std::array<FoTermId, 1>{tx});
                            FoTermId tt = arena_.mk_const(bool_true_sym_);
                            FoTermId ff = arena_.mk_const(bool_false_sym_);
                            emit_clause({FoLit{false, false, sel_atom, kNullTerm}, FoLit{true, true, x[m], tt}});
                            emit_clause({FoLit{true, false, sel_atom, kNullTerm}, FoLit{true, true, x[m], ff}});
                        } else {
                            FoTermId sel_app = arena_.mk_app(sit->second, std::array<FoTermId, 1>{tx});
                            emit_clause({FoLit{true, true, sel_app, x[m]}});
                        }
                    }
                }
                FunctionSymbol* tfn = th_.instantiate_dt_tester(sym, ctors[i].name, rs);
                auto tit = sym_map_.find(tfn);
                if (tit != sym_map_.end()) {
                    any_tester_used = true;
                    tester_syms[i] = tit->second;
                    emit_clause({FoLit{true, false, arena_.mk_app(tit->second, std::array<FoTermId, 1>{tx}), kNullTerm}});
                    for (size_t j = 0; j < nc; ++j) {
                        if (j == i) continue;
                        uint16_t v2 = 0;
                        std::vector<FoTermId> y;
                        for (FoSortId s : ctor_arg_sorts[j]) y.push_back(make_var(s, v2++));
                        FoTermId ty = arena_.mk_app(ctor_syms[j], y);
                        emit_clause({FoLit{false, false, arena_.mk_app(tit->second, std::array<FoTermId, 1>{ty}), kNullTerm}});
                    }
                }
            }

            // Helper: build `C_i(sel_0(xv), ..., sel_{k-1}(xv))` for a non-Bool-field constructor `i`.
            auto build_ctor_reconstruct = [&](size_t i, FoTermId xv) -> FoTermId {
                const size_t ar = ctor_arg_sorts[i].size();
                if (ar == 0) return arena_.mk_const(ctor_syms[i]);
                if (!ctor_sels_non_bool[i] || ar > 8) return kNullTerm;
                std::vector<FoTermId> sargs;
                sargs.reserve(ar);
                for (size_t m = 0; m < ar; ++m) {
                    if (sel_syms[i][m] == UINT32_MAX) {
                        FunctionSymbol* sfn = th_.instantiate_dt_selector(sym, i, m, dt_args);
                        sel_syms[i][m] = get_or_add_sym(sfn, false);
                        // Also emit selector projection law `sel_m(C_i(x...)) = x_m`!
                        uint16_t vc = 0;
                        std::vector<FoTermId> x;
                        for (FoSortId s : ctor_arg_sorts[i]) x.push_back(make_var(s, vc++));
                        FoTermId tx = arena_.mk_app(ctor_syms[i], x);
                        FoTermId sel_app = arena_.mk_app(sel_syms[i][m], std::array<FoTermId, 1>{tx});
                        emit_clause({FoLit{true, true, sel_app, x[m]}});
                    }
                    sargs.push_back(arena_.mk_app(sel_syms[i][m], std::array<FoTermId, 1>{xv}));
                }
                return arena_.mk_app(ctor_syms[i], sargs);
            };

            // 4. Singleton / 1-constructor DT exhaustiveness & discriminator axioms (ALWAYS sound & tiny!):
            //    - `nc == 1, ar == 0` (Unit type): `∀x. x = C_0`
            //    - `nc == 1, ar >= 1` (1-ctor record): `∀x. x = C_0(sel_1(x), ..., sel_k(x))` and `∀x. (_ is C_0)(x)`
            if (nc == 1) {
                FoTermId xv = make_var(dt_sort_id, 0);
                if (tester_syms[0] != UINT32_MAX) {
                    emit_clause({FoLit{true, false, arena_.mk_app(tester_syms[0], std::array<FoTermId, 1>{xv}), kNullTerm}});
                }
                if (ctor_arg_sorts[0].empty()) {
                    emit_clause({FoLit{true, true, xv, arena_.mk_const(ctor_syms[0])}});
                } else if (ctor_sels_non_bool[0] && ctor_arg_sorts[0].size() <= 6 &&
                           (any_selector_used || any_tester_used || ctor_arg_sorts[0].size() <= 3)) {
                    FoTermId recon = build_ctor_reconstruct(0, xv);
                    if (recon != kNullTerm) {
                        emit_clause({FoLit{true, true, xv, recon}});
                    }
                }
            }

            // 5. Multi-constructor DT exhaustiveness & tester-to-constructor bridge:
            //    - Whenever any tester `(_ is C_i)` is referenced and `nc <= 8`:
            //      emit exhaustiveness `(_ is C_0)(x) ∨ ... ∨ (_ is C_{nc-1})(x)` AND
            //      `¬(_ is C_i)(x) ∨ x = C_i(sel_1(x), ..., sel_k(x))` for used testers!
            //    - For finite enumerations (`2 <= nc <= 4`, all 0-ary ctors): emit `x = C_0 ∨ ... ∨ x = C_{nc-1}`!
            if (nc >= 2 && any_tester_used && nc <= (small_problem ? 8u : 6u)) {
                FoTermId xv = make_var(dt_sort_id, 0);
                std::vector<FoLit> exh;
                exh.reserve(nc);
                for (size_t i = 0; i < nc; ++i) {
                    const bool was_used = (tester_syms[i] != UINT32_MAX);
                    if (!was_used) {
                        FunctionSymbol* tfn = th_.instantiate_dt_tester(sym, ctors[i].name, rs);
                        tester_syms[i] = get_or_add_sym(tfn, true);
                        uint16_t vc = 0;
                        std::vector<FoTermId> x;
                        for (FoSortId s : ctor_arg_sorts[i]) x.push_back(make_var(s, vc++));
                        FoTermId tx = arena_.mk_app(ctor_syms[i], x);
                        emit_clause({FoLit{true, false, arena_.mk_app(tester_syms[i], std::array<FoTermId, 1>{tx}), kNullTerm}});
                        for (size_t j = 0; j < nc; ++j) {
                            if (j == i) continue;
                            uint16_t v2 = 0;
                            std::vector<FoTermId> y;
                            for (FoSortId s : ctor_arg_sorts[j]) y.push_back(make_var(s, v2++));
                            FoTermId ty = arena_.mk_app(ctor_syms[j], y);
                            emit_clause({FoLit{false, false, arena_.mk_app(tester_syms[i], std::array<FoTermId, 1>{ty}), kNullTerm}});
                        }
                    }
                    FoTermId tatom = arena_.mk_app(tester_syms[i], std::array<FoTermId, 1>{xv});
                    exh.push_back(FoLit{true, false, tatom, kNullTerm});
                    if (was_used && ctor_sels_non_bool[i] && ctor_arg_sorts[i].size() <= 4) {
                        FoTermId recon = build_ctor_reconstruct(i, xv);
                        if (recon != kNullTerm) {
                            emit_clause({FoLit{false, false, tatom, kNullTerm}, FoLit{true, true, xv, recon}});
                        }
                    }
                }
                emit_clause(std::move(exh));
            } else if (nc >= 2 && nc <= 4) {
                bool all_nullary = true;
                for (size_t i = 0; i < nc; ++i) {
                    if (!ctor_arg_sorts[i].empty()) { all_nullary = false; break; }
                }
                if (all_nullary) {
                    FoTermId xv = make_var(dt_sort_id, 0);
                    std::vector<FoLit> exh;
                    exh.reserve(nc);
                    for (size_t i = 0; i < nc; ++i) {
                        exh.push_back(FoLit{true, true, xv, arena_.mk_const(ctor_syms[i])});
                    }
                    emit_clause(std::move(exh));
                }
            }
        }
    }

    FoTermId rewrite_consts(FoTermId t,
                            const std::unordered_map<FoTermId, FoTermId>& rep_map,
                            const std::unordered_map<FoTermId, std::vector<uint32_t>>& rep_orig,
                            std::vector<uint32_t>& out_orig) {
        if (is_var(t)) return t;
        const uint16_t ar = arena_.arity_of(t);
        if (ar == 0) {
            auto it = rep_map.find(t);
            if (it != rep_map.end()) {
                if (auto oit = rep_orig.find(t); oit != rep_orig.end()) {
                    out_orig = merge_origins(out_orig, oit->second);
                }
                return it->second;
            }
            return t;
        }
        const FoSymId sym = arena_.sym_of(t);
        const uint32_t off = arena_.node(t).args_offset;
        std::array<FoTermId, 8> small_args;
        std::vector<FoTermId> big_args;
        FoTermId* dst = nullptr;
        if (ar <= small_args.size()) {
            dst = small_args.data();
        } else {
            big_args.resize(ar);
            dst = big_args.data();
        }
        bool changed = false;
        for (uint16_t i = 0; i < ar; ++i) {
            FoTermId a = arena_.arg_at(off, i);
            FoTermId na = rewrite_consts(a, rep_map, rep_orig, out_orig);
            if (na != a) changed = true;
            dst[i] = na;
        }
        return changed ? arena_.mk_app(sym, std::span<const FoTermId>(dst, ar)) : t;
    }

    bool term_contains_sym(FoTermId t, FoSymId target) const noexcept {
        if (is_var(t)) return false;
        if (arena_.sym_of(t) == target) return true;
        const uint32_t off = arena_.node(t).args_offset;
        const uint16_t ar = arena_.arity_of(t);
        for (uint16_t i = 0; i < ar; ++i) {
            if (term_contains_sym(arena_.arg_at(off, i), target)) return true;
        }
        return false;
    }

    bool has_distinct_var_args(FoTermId atom, std::vector<FoTermId>& out_vars) const {
        out_vars.clear();
        if (is_var(atom)) return false;
        const uint32_t off = arena_.node(atom).args_offset;
        const uint16_t ar = arena_.arity_of(atom);
        out_vars.reserve(ar);
        for (uint16_t i = 0; i < ar; ++i) {
            FoTermId a = arena_.arg_at(off, i);
            if (!is_var(a)) return false;
            if (std::find(out_vars.begin(), out_vars.end(), a) != out_vars.end()) return false;
            out_vars.push_back(a);
        }
        return true;
    }

    bool vars_subset_of(FoTermId t, const std::vector<FoTermId>& allowed) const noexcept {
        if (is_var(t)) {
            return std::find(allowed.begin(), allowed.end(), t) != allowed.end();
        }
        if (arena_.is_ground(t)) return true;
        const uint32_t off = arena_.node(t).args_offset;
        const uint16_t ar = arena_.arity_of(t);
        for (uint16_t i = 0; i < ar; ++i) {
            if (!vars_subset_of(arena_.arg_at(off, i), allowed)) return false;
        }
        return true;
    }

    // Bottom-up rewriting of acyclic function definition `def_sym(def_vars...) -> def_rhs`.
    FoTermId rewrite_func_def(FoTermId t,
                              FoSymId def_sym,
                              const std::vector<FoTermId>& def_vars,
                              FoTermId def_rhs,
                              bool& changed,
                              bool& hit_cap) {
        if (is_var(t)) return t;
        const FoSymId sym = arena_.sym_of(t);
        const uint32_t off = arena_.node(t).args_offset;
        const uint16_t ar = arena_.arity_of(t);
        std::array<FoTermId, 8> small_args;
        std::vector<FoTermId> big_args;
        FoTermId* dst = nullptr;
        if (ar <= small_args.size()) {
            dst = small_args.data();
        } else {
            big_args.resize(ar);
            dst = big_args.data();
        }
        bool arg_ch = false;
        for (uint16_t i = 0; i < ar; ++i) {
            FoTermId a = arena_.arg_at(off, i);
            FoTermId na = rewrite_func_def(a, def_sym, def_vars, def_rhs, arg_ch, hit_cap);
            dst[i] = na;
        }
        if (arg_ch) {
            changed = true;
            t = arena_.mk_app(sym, std::span<const FoTermId>(dst, ar));
        }
        if (sym == def_sym && ar == def_vars.size()) {
            FoSubst sub;
            for (uint16_t i = 0; i < ar; ++i) {
                sub.bind(def_vars[i], dst[i]);
            }
            FoTermId repl = fo_apply_match_subst(arena_, def_rhs, sub);
            if (arena_.weight_of(repl) <= 80u) {
                changed = true;
                return repl;
            }
            hit_cap = true;
        }
        return t;
    }

    void mark_term_syms_impure(FoTermId t, std::vector<uint8_t>& impure) const {
        if (is_var(t)) return;
        const FoSymId sym = arena_.sym_of(t);
        if (sym < impure.size()) impure[sym] = 1;
        const uint32_t off = arena_.node(t).args_offset;
        const uint16_t ar = arena_.arity_of(t);
        for (uint16_t i = 0; i < ar; ++i) {
            mark_term_syms_impure(arena_.arg_at(off, i), impure);
        }
    }

    static bool is_direct_tautology(const std::vector<FoLit>& lits) noexcept {
        for (size_t i = 0; i < lits.size(); ++i) {
            const FoLit& a = lits[i];
            if (a.is_eq && a.positive && a.lhs == a.rhs) return true;
            for (size_t j = i + 1; j < lits.size(); ++j) {
                const FoLit& b = lits[j];
                if (a.is_eq == b.is_eq && a.positive != b.positive &&
                    a.lhs == b.lhs && a.rhs == b.rhs) {
                    return true;
                }
            }
        }
        return false;
    }

    struct GroundAtomKey {
        bool is_eq = false;
        FoTermId lhs = kNullTerm;
        FoTermId rhs = kNullTerm;
        bool operator==(const GroundAtomKey& o) const noexcept {
            return is_eq == o.is_eq && lhs == o.lhs && rhs == o.rhs;
        }
    };

    struct GroundAtomHash {
        size_t operator()(const GroundAtomKey& k) const noexcept {
            uint64_t h = (static_cast<uint64_t>(k.lhs) << 32) ^ static_cast<uint64_t>(k.rhs);
            if (k.is_eq) h ^= 0xAAAAAAAAAAAAAAAAULL;
            return static_cast<size_t>(h ^ (h >> 33));
        }
    };

    void preprocess_clauses() {
        if (res_.trivially_unsat || res_.clauses.empty()) return;

        FoArithContext arith;
        if (has_theory_) {
            arith.init(th_, arena_, res_.theory_ctx);
        }

        std::vector<uint8_t> is_seed(res_.clauses.size(), 0);
        for (uint32_t sci : res_.seed_clauses) {
            if (sci < is_seed.size()) is_seed[sci] = 1;
        }

        auto pid_of = [&](size_t i) noexcept -> uint32_t {
            return (proof_ && i < res_.clause_proof_ids.size()) ? res_.clause_proof_ids[i] : kNoProofStep;
        };

        for (int round = 0; round < 4; ++round) {
            if (is_expired()) break;
            bool changed = false;

            // 0. Non-ground Linear Arithmetic Constant Folding, Cancellation, & GVE!
            if (arith.has_arith()) {
                std::vector<std::vector<FoLit>> next_cl;
                std::vector<std::vector<uint32_t>> next_orig;
                std::vector<uint32_t> next_pid;
                std::vector<uint8_t> next_seed;
                next_cl.reserve(res_.clauses.size());
                next_orig.reserve(res_.clauses.size());
                if (proof_) next_pid.reserve(res_.clauses.size());
                next_seed.reserve(res_.clauses.size());

                for (size_t i = 0; i < res_.clauses.size(); ++i) {
                    auto& cl = res_.clauses[i];
                    auto& orig = res_.clause_origins[i];
                    uint32_t cpid = pid_of(i);
                    bool cl_taut = false;

                    ArithSimpResult asr = arith.simplify_clause_arith(arena_, cl, &res_.arith_simplifications);
                    if (asr == ArithSimpResult::Tautology) {
                        changed = true;
                        continue;
                    }
                    if (asr == ArithSimpResult::Modified) {
                        changed = true;
                        if (cl.empty()) {
                            res_.trivially_unsat = true;
                            res_.unsat_origins = std::move(orig);
                            if (proof_) res_.unsat_proof_id = proof_->record_step("arith_simplify", {cpid}, {});
                            return;
                        }
                        if (normalize_clause_lits(arena_, cl)) {
                            continue;
                        }
                        if (proof_) cpid = proof_->record_step("arith_simplify", {cpid}, cl);
                        if (cl.empty()) {
                            res_.trivially_unsat = true;
                            res_.unsat_origins = std::move(orig);
                            if (proof_) res_.unsat_proof_id = cpid;
                            return;
                        }
                    }

                    if (opts_.enable_gve) {
                        ArithSimpResult gr = arith.apply_gve(
                            arena_, cl, /*shield_abstraction=*/false, &res_.gve_eliminations);
                        if (gr == ArithSimpResult::Tautology) {
                            changed = true;
                            cl_taut = true;
                        } else if (gr == ArithSimpResult::Modified) {
                            changed = true;
                            if (cl.empty()) {
                                res_.trivially_unsat = true;
                                res_.unsat_origins = std::move(orig);
                                if (proof_) res_.unsat_proof_id = proof_->record_step("gve", {cpid}, {});
                                return;
                            }
                            if (normalize_clause_lits(arena_, cl)) {
                                cl_taut = true;
                            } else {
                                if (proof_) cpid = proof_->record_step("gve", {cpid}, cl);
                                if (cl.empty()) {
                                    res_.trivially_unsat = true;
                                    res_.unsat_origins = std::move(orig);
                                    if (proof_) res_.unsat_proof_id = cpid;
                                    return;
                                }
                            }
                        }
                    }
                    if (!cl_taut && opts_.enable_ine) {
                        ArithSimpResult ir = arith.apply_ine(
                            arena_, cl, /*max_pairs=*/4, &res_.ine_eliminations);
                        if (ir == ArithSimpResult::Tautology) {
                            changed = true;
                            cl_taut = true;
                        } else if (ir == ArithSimpResult::Modified) {
                            changed = true;
                            if (cl.empty()) {
                                res_.trivially_unsat = true;
                                res_.unsat_origins = std::move(orig);
                                if (proof_) res_.unsat_proof_id = proof_->record_step("ine", {cpid}, {});
                                return;
                            }
                            if (normalize_clause_lits(arena_, cl)) {
                                cl_taut = true;
                            } else {
                                if (proof_) cpid = proof_->record_step("ine", {cpid}, cl);
                                if (cl.empty()) {
                                    res_.trivially_unsat = true;
                                    res_.unsat_origins = std::move(orig);
                                    if (proof_) res_.unsat_proof_id = cpid;
                                    return;
                                }
                            }
                        }
                    }
                    if (cl_taut) continue;
                    next_cl.push_back(std::move(cl));
                    next_orig.push_back(std::move(orig));
                    if (proof_) next_pid.push_back(cpid);
                    next_seed.push_back(is_seed[i]);
                }
                res_.clauses = std::move(next_cl);
                res_.clause_origins = std::move(next_orig);
                if (proof_) res_.clause_proof_ids = std::move(next_pid);
                is_seed = std::move(next_seed);
                if (res_.clauses.empty()) break;
            }

            // 1. Exact duplicate clause elimination (preserving seed flag & smaller origin set).
            {
                std::unordered_map<uint64_t, std::vector<size_t>> seen;
                seen.reserve(res_.clauses.size());
                std::vector<std::vector<FoLit>> next_cl;
                std::vector<std::vector<uint32_t>> next_orig;
                std::vector<uint32_t> next_pid;
                std::vector<uint8_t> next_seed;
                next_cl.reserve(res_.clauses.size());
                next_orig.reserve(res_.clauses.size());
                if (proof_) next_pid.reserve(res_.clauses.size());
                next_seed.reserve(res_.clauses.size());
                for (size_t i = 0; i < res_.clauses.size(); ++i) {
                    const uint64_t h = hash_clause_lits(res_.clauses[i]);
                    bool dup = false;
                    auto& bucket = seen[h];
                    for (size_t idx : bucket) {
                        if (next_cl[idx] == res_.clauses[i]) {
                            next_seed[idx] |= is_seed[i];
                            if (res_.clause_origins[i].size() < next_orig[idx].size()) {
                                next_orig[idx] = std::move(res_.clause_origins[i]);
                                if (proof_) next_pid[idx] = pid_of(i);
                            }
                            dup = true;
                            break;
                        }
                    }
                    if (!dup) {
                        bucket.push_back(next_cl.size());
                        next_cl.push_back(std::move(res_.clauses[i]));
                        next_orig.push_back(std::move(res_.clause_origins[i]));
                        if (proof_) next_pid.push_back(pid_of(i));
                        next_seed.push_back(is_seed[i]);
                    }
                }
                res_.clauses = std::move(next_cl);
                res_.clause_origins = std::move(next_orig);
                if (proof_) res_.clause_proof_ids = std::move(next_pid);
                is_seed = std::move(next_seed);
            }

            // 2. Ground constant-equality union-find propagation (`c1 = c2` for 0-ary constants).
            //    Tracks exact UF spanning-tree origins and NEVER collapses two theory constants
            //    (e.g. `0 = 1`) into a tautology!
            {
                struct UfNode {
                    FoTermId parent = kNullTerm;
                    std::vector<uint32_t> edge_orig;
                    std::vector<uint32_t> edge_pids;
                };
                std::unordered_map<FoTermId, UfNode> uf;
                auto find_rep = [&](auto& self, FoTermId x) -> std::tuple<FoTermId, std::vector<uint32_t>, std::vector<uint32_t>> {
                    auto it = uf.find(x);
                    if (it == uf.end() || it->second.parent == x) {
                        return {x, {}, {}};
                    }
                    auto [r, porig, ppids] = self(self, it->second.parent);
                    it->second.parent = r;
                    it->second.edge_orig = merge_origins(it->second.edge_orig, porig);
                    if (proof_) it->second.edge_pids = merge_origins(it->second.edge_pids, ppids);
                    return {r, it->second.edge_orig, it->second.edge_pids};
                };
                for (size_t ci = 0; ci < res_.clauses.size(); ++ci) {
                    const auto& cl = res_.clauses[ci];
                    if (cl.size() != 1 || !cl[0].is_eq || !cl[0].positive) continue;
                    FoTermId a = cl[0].lhs;
                    FoTermId b = cl[0].rhs;
                    if (is_var(a) || is_var(b) || a == b) continue;
                    if (arena_.arity_of(a) != 0 || arena_.arity_of(b) != 0) continue;
                    const auto& sa = arena_.sym_info(arena_.sym_of(a));
                    const auto& sb = arena_.sym_info(arena_.sym_of(b));
                    const bool a_prot = sa.is_theory || sa.is_ctor || sa.is_dt_builtin;
                    const bool b_prot = sb.is_theory || sb.is_ctor || sb.is_dt_builtin;
                    if (a_prot && b_prot) continue; // Never collapse `0 = 1` or `nil = c`!
                    if (!uf.count(a)) uf[a] = UfNode{a, {}, {}};
                    if (!uf.count(b)) uf[b] = UfNode{b, {}, {}};
                    auto [ra, oa, pa] = find_rep(find_rep, a);
                    auto [rb, ob, pb] = find_rep(find_rep, b);
                    if (ra != rb) {
                        const auto& sra = arena_.sym_info(arena_.sym_of(ra));
                        const auto& srb = arena_.sym_info(arena_.sym_of(rb));
                        const bool ra_prot = sra.is_theory || sra.is_ctor || sra.is_dt_builtin;
                        const bool rb_prot = srb.is_theory || srb.is_ctor || srb.is_dt_builtin;
                        if (ra_prot && rb_prot) continue;
                        std::vector<uint32_t> link_orig = merge_origins(merge_origins(oa, ob), res_.clause_origins[ci]);
                        std::vector<uint32_t> link_pids;
                        if (proof_) {
                            link_pids = merge_origins(pa, pb);
                            uint32_t cpid = pid_of(ci);
                            if (cpid != kNoProofStep) link_pids = merge_origins(link_pids, {cpid});
                        }
                        const bool keep_a = ra_prot ? true : (rb_prot ? false : (ra < rb));
                        if (keep_a) {
                            uf[rb].parent = ra;
                            uf[rb].edge_orig = std::move(link_orig);
                            uf[rb].edge_pids = std::move(link_pids);
                        } else {
                            uf[ra].parent = rb;
                            uf[ra].edge_orig = std::move(link_orig);
                            uf[ra].edge_pids = std::move(link_pids);
                        }
                    }
                }
                std::unordered_map<FoTermId, FoTermId> rep_map;
                std::unordered_map<FoTermId, std::vector<uint32_t>> rep_orig;
                std::unordered_map<FoTermId, std::vector<uint32_t>> rep_pids;
                for (const auto& [k, _] : uf) {
                    auto [r, o, p] = find_rep(find_rep, k);
                    if (r != k) {
                        rep_map[k] = r;
                        rep_orig[k] = std::move(o);
                        if (proof_) rep_pids[k] = std::move(p);
                    }
                }
                if (!rep_map.empty()) {
                    changed = true;
                    std::vector<std::vector<FoLit>> next_cl;
                    std::vector<std::vector<uint32_t>> next_orig;
                    std::vector<uint32_t> next_pid;
                    std::vector<uint8_t> next_seed;
                    next_cl.reserve(res_.clauses.size());
                    next_orig.reserve(res_.clauses.size());
                    if (proof_) next_pid.reserve(res_.clauses.size());
                    next_seed.reserve(res_.clauses.size());
                    for (size_t i = 0; i < res_.clauses.size(); ++i) {
                        auto& cl = res_.clauses[i];
                        auto& orig = res_.clause_origins[i];
                        uint32_t cpid = pid_of(i);
                        std::vector<uint32_t> used_pids;
                        if (proof_ && cpid != kNoProofStep) used_pids.push_back(cpid);
                        bool cl_mod = false;
                        for (FoLit& l : cl) {
                            FoTermId nl = rewrite_consts(l.lhs, rep_map, rep_orig, orig);
                            if (nl != l.lhs) {
                                if (proof_) rewrite_consts(l.lhs, rep_map, rep_pids, used_pids);
                                l.lhs = nl;
                                cl_mod = true;
                            }
                            if (l.is_eq) {
                                FoTermId nr = rewrite_consts(l.rhs, rep_map, rep_orig, orig);
                                if (nr != l.rhs) {
                                    if (proof_) rewrite_consts(l.rhs, rep_map, rep_pids, used_pids);
                                    l.rhs = nr;
                                    cl_mod = true;
                                }
                            }
                        }
                        if (cl_mod) {
                            if (normalize_clause_lits(arena_, cl)) continue; // tautology
                            if (proof_) cpid = proof_->record_step("demodulation", used_pids, cl);
                            if (cl.empty()) {
                                res_.trivially_unsat = true;
                                res_.unsat_origins = std::move(orig);
                                if (proof_) res_.unsat_proof_id = cpid;
                                return;
                            }
                        }
                        next_cl.push_back(std::move(cl));
                        next_orig.push_back(std::move(orig));
                        if (proof_) next_pid.push_back(cpid);
                        next_seed.push_back(is_seed[i]);
                    }
                    res_.clauses = std::move(next_cl);
                    res_.clause_origins = std::move(next_orig);
                    if (proof_) res_.clause_proof_ids = std::move(next_pid);
                    is_seed = std::move(next_seed);
                }
            }

            // 3. Ground unit literal subsumption & unit resolution (tracking exact origins).
            {
                struct GroundUnitInfo {
                    uint8_t mask = 0;
                    std::vector<uint32_t> pos_orig;
                    std::vector<uint32_t> neg_orig;
                    uint32_t pos_pid = kNoProofStep;
                    uint32_t neg_pid = kNoProofStep;
                };
                std::unordered_map<GroundAtomKey, GroundUnitInfo, GroundAtomHash> g_units;
                for (size_t ci = 0; ci < res_.clauses.size(); ++ci) {
                    const auto& cl = res_.clauses[ci];
                    if (cl.size() != 1) continue;
                    const FoLit& l = cl[0];
                    if (!arena_.is_ground(l.lhs)) continue;
                    if (l.is_eq && !arena_.is_ground(l.rhs)) continue;
                    GroundAtomKey key{l.is_eq, l.lhs, l.is_eq ? l.rhs : kNullTerm};
                    auto& info = g_units[key];
                    if (l.positive) {
                        if (!(info.mask & 1u) || res_.clause_origins[ci].size() < info.pos_orig.size()) {
                            info.pos_orig = res_.clause_origins[ci];
                            info.pos_pid = pid_of(ci);
                        }
                        info.mask |= 1u;
                    } else {
                        if (!(info.mask & 2u) || res_.clause_origins[ci].size() < info.neg_orig.size()) {
                            info.neg_orig = res_.clause_origins[ci];
                            info.neg_pid = pid_of(ci);
                        }
                        info.mask |= 2u;
                    }
                    if (info.mask == 3u) {
                        res_.trivially_unsat = true;
                        res_.unsat_origins = merge_origins(info.pos_orig, info.neg_orig);
                        if (proof_) {
                            res_.unsat_proof_id = proof_->record_step(
                                "resolution", {info.pos_pid, info.neg_pid}, {});
                        }
                        return;
                    }
                }
                if (!g_units.empty()) {
                    std::vector<std::vector<FoLit>> next_cl;
                    std::vector<std::vector<uint32_t>> next_orig;
                    std::vector<uint32_t> next_pid;
                    std::vector<uint8_t> next_seed;
                    next_cl.reserve(res_.clauses.size());
                    next_orig.reserve(res_.clauses.size());
                    if (proof_) next_pid.reserve(res_.clauses.size());
                    next_seed.reserve(res_.clauses.size());
                    for (size_t i = 0; i < res_.clauses.size(); ++i) {
                        auto& cl = res_.clauses[i];
                        auto& orig = res_.clause_origins[i];
                        uint32_t cpid = pid_of(i);
                        if (cl.size() <= 1) {
                            next_cl.push_back(std::move(cl));
                            next_orig.push_back(std::move(orig));
                            if (proof_) next_pid.push_back(cpid);
                            next_seed.push_back(is_seed[i]);
                            continue;
                        }
                        bool subsumed = false;
                        bool shrunk = false;
                        std::vector<FoLit> kept;
                        std::vector<uint32_t> res_pids;
                        if (proof_ && cpid != kNoProofStep) res_pids.push_back(cpid);
                        kept.reserve(cl.size());
                        for (const FoLit& l : cl) {
                            if (arena_.is_ground(l.lhs) && (!l.is_eq || arena_.is_ground(l.rhs))) {
                                GroundAtomKey key{l.is_eq, l.lhs, l.is_eq ? l.rhs : kNullTerm};
                                if (auto it = g_units.find(key); it != g_units.end()) {
                                    const uint8_t need = l.positive ? 1u : 2u;
                                    if (it->second.mask & need) {
                                        subsumed = true;
                                        break;
                                    } else {
                                        shrunk = true;
                                        orig = merge_origins(orig, l.positive ? it->second.neg_orig
                                                                              : it->second.pos_orig);
                                        if (proof_) {
                                            uint32_t upid = l.positive ? it->second.neg_pid : it->second.pos_pid;
                                            if (upid != kNoProofStep) res_pids.push_back(upid);
                                        }
                                        continue;
                                    }
                                }
                            }
                            kept.push_back(l);
                        }
                        if (subsumed) {
                            changed = true;
                            continue;
                        }
                        if (shrunk) {
                            changed = true;
                            if (kept.empty()) {
                                res_.trivially_unsat = true;
                                res_.unsat_origins = std::move(orig);
                                if (proof_) res_.unsat_proof_id = proof_->record_step("unit_resolution", res_pids, {});
                                return;
                            }
                            if (normalize_clause_lits(arena_, kept)) continue;
                            if (proof_) cpid = proof_->record_step("unit_resolution", res_pids, kept);
                            if (kept.empty()) {
                                res_.trivially_unsat = true;
                                res_.unsat_origins = std::move(orig);
                                if (proof_) res_.unsat_proof_id = cpid;
                                return;
                            }
                            next_cl.push_back(std::move(kept));
                            next_orig.push_back(std::move(orig));
                            if (proof_) next_pid.push_back(cpid);
                            next_seed.push_back(is_seed[i]);
                        } else {
                            next_cl.push_back(std::move(cl));
                            next_orig.push_back(std::move(orig));
                            if (proof_) next_pid.push_back(cpid);
                            next_seed.push_back(is_seed[i]);
                        }
                    }
                    res_.clauses = std::move(next_cl);
                    res_.clause_origins = std::move(next_orig);
                    if (proof_) res_.clause_proof_ids = std::move(next_pid);
                    is_seed = std::move(next_seed);
                }
            }

            // 4. Acyclic Function Definition Elimination:
            //    Unit positive equation `f(x1..xk) = rhs` where `f` is uninterpreted,
            //    `x1..xk` are distinct vars, `vars(rhs) ⊆ {x1..xk}`, and `f ∉ rhs`.
            if (res_.clauses.size() <= 4000) {
                const uint32_t nsyms = arena_.num_syms();
                std::vector<uint32_t> sym_clause_occ(nsyms, 0u);
                std::vector<FoSymId> tmp_syms;
                for (const auto& cl : res_.clauses) {
                    tmp_syms.clear();
                    for (const FoLit& l : cl) {
                        arena_.collect_syms(l.lhs, tmp_syms);
                        if (l.is_eq) arena_.collect_syms(l.rhs, tmp_syms);
                    }
                    for (FoSymId s : tmp_syms) {
                        if (s < nsyms) ++sym_clause_occ[s];
                    }
                }

                std::vector<uint8_t> dead(res_.clauses.size(), 0);
                uint32_t elim_count = 0;
                std::vector<FoTermId> def_vars;
                for (size_t ci = 0; ci < res_.clauses.size() && elim_count < 48; ++ci) {
                    if (dead[ci] || res_.clauses[ci].size() != 1) continue;
                    const FoLit& ul = res_.clauses[ci][0];
                    if (!ul.is_eq || !ul.positive) continue;

                    auto try_def = [&](FoTermId cand_lhs, FoTermId cand_rhs) -> bool {
                        if (is_var(cand_lhs)) return false;
                        const FoSymId fsym = arena_.sym_of(cand_lhs);
                        const auto& fsi = arena_.sym_info(fsym);
                        if (fsi.is_pred || fsi.is_ctor || fsi.is_theory || fsi.is_dt_builtin) return false;
                        const uint32_t rhs_w = arena_.weight_of(cand_rhs);
                        const uint32_t lhs_w = arena_.weight_of(cand_lhs);
                        if (rhs_w > 8u) return false;
                        if (!has_distinct_var_args(cand_lhs, def_vars)) return false;
                        if (term_contains_sym(cand_rhs, fsym)) return false;
                        if (!vars_subset_of(cand_rhs, def_vars)) return false;
                        const uint32_t occ = (fsym < nsyms) ? sym_clause_occ[fsym] : 0u;
                        if (def_vars.empty() && rhs_w > 1u && occ > 3u) return false;
                        if (occ > 32u && rhs_w > lhs_w) return false;

                        const std::vector<uint32_t> def_orig = res_.clause_origins[ci];
                        const uint32_t def_pid = pid_of(ci);
                        bool hit_cap = false;
                        bool any_rewrote = false;
                        for (size_t j = 0; j < res_.clauses.size(); ++j) {
                            if (j == ci || dead[j]) continue;
                            bool mod = false;
                            for (FoLit& l : res_.clauses[j]) {
                                l.lhs = rewrite_func_def(l.lhs, fsym, def_vars, cand_rhs, mod, hit_cap);
                                if (l.is_eq) {
                                    l.rhs = rewrite_func_def(l.rhs, fsym, def_vars, cand_rhs, mod, hit_cap);
                                }
                            }
                            if (mod) {
                                any_rewrote = true;
                                res_.clause_origins[j] = merge_origins(res_.clause_origins[j], def_orig);
                                if (normalize_clause_lits(arena_, res_.clauses[j])) {
                                    dead[j] = 1;
                                } else {
                                    if (proof_) {
                                        res_.clause_proof_ids[j] = proof_->record_step(
                                            "demodulation", {pid_of(j), def_pid}, res_.clauses[j]);
                                    }
                                    if (res_.clauses[j].empty()) {
                                        res_.trivially_unsat = true;
                                        res_.unsat_origins = res_.clause_origins[j];
                                        if (proof_) res_.unsat_proof_id = res_.clause_proof_ids[j];
                                        return true;
                                    }
                                }
                            }
                        }
                        if (!hit_cap) {
                            dead[ci] = 1;
                            changed = true;
                            ++elim_count;
                            return true;
                        }
                        if (any_rewrote) {
                            changed = true;
                            ++elim_count;
                            return true;
                        }
                        return false;
                    };

                    if (try_def(ul.lhs, ul.rhs)) {
                        if (res_.trivially_unsat) return;
                    } else if (try_def(ul.rhs, ul.lhs)) {
                        if (res_.trivially_unsat) return;
                    }
                }
                if (elim_count > 0) {
                    std::vector<std::vector<FoLit>> next_cl;
                    std::vector<std::vector<uint32_t>> next_orig;
                    std::vector<uint32_t> next_pid;
                    std::vector<uint8_t> next_seed;
                    next_cl.reserve(res_.clauses.size());
                    next_orig.reserve(res_.clauses.size());
                    if (proof_) next_pid.reserve(res_.clauses.size());
                    next_seed.reserve(res_.clauses.size());
                    for (size_t i = 0; i < res_.clauses.size(); ++i) {
                        if (dead[i]) continue;
                        next_cl.push_back(std::move(res_.clauses[i]));
                        next_orig.push_back(std::move(res_.clause_origins[i]));
                        if (proof_) next_pid.push_back(pid_of(i));
                        next_seed.push_back(is_seed[i]);
                    }
                    res_.clauses = std::move(next_cl);
                    res_.clause_origins = std::move(next_orig);
                    if (proof_) res_.clause_proof_ids = std::move(next_pid);
                    is_seed = std::move(next_seed);
                }
            }

            // 5. Acyclic Predicate Definition Elimination:
            //    Phase A: Single-literal equivalences `P(x1..xk) <=> L(x1..xk)`.
            //    Phase B: Bounded 1-vs-N acyclic predicate elimination by flat resolution.
            if (res_.clauses.size() <= 4000) {
                const uint32_t nsyms = arena_.num_syms();
                std::vector<uint8_t> impure(nsyms, 0);
                std::vector<uint32_t> pred_occ(nsyms, 0);
                for (const auto& cl : res_.clauses) {
                    for (const FoLit& l : cl) {
                        if (l.is_eq) {
                            mark_term_syms_impure(l.lhs, impure);
                            mark_term_syms_impure(l.rhs, impure);
                        } else {
                            const FoSymId ps = arena_.sym_of(l.lhs);
                            if (ps < nsyms) ++pred_occ[ps];
                            for (FoTermId a : arena_.args(l.lhs)) {
                                mark_term_syms_impure(a, impure);
                            }
                        }
                    }
                }

                // Phase A: detect pairs `¬P(x) ∨ L` and `P(y) ∨ ¬L[y/x]`.
                struct HalfDef {
                    size_t cid = 0;
                    bool p_pos = false;
                    std::vector<FoTermId> vars;
                    FoLit other;
                };
                std::unordered_map<FoSymId, std::vector<HalfDef>> half_defs;
                std::vector<FoTermId> tmp_vars;
                for (size_t ci = 0; ci < res_.clauses.size(); ++ci) {
                    const auto& cl = res_.clauses[ci];
                    if (cl.size() != 2) continue;
                    for (size_t li = 0; li < 2; ++li) {
                        const FoLit& pl = cl[li];
                        const FoLit& ol = cl[1 - li];
                        if (pl.is_eq) continue;
                        const FoSymId ps = arena_.sym_of(pl.lhs);
                        const auto& psi = arena_.sym_info(ps);
                        if (!psi.is_pred || psi.is_theory || psi.is_dt_builtin || impure[ps]) continue;
                        if (pred_occ[ps] > 80u) continue;
                        if (!has_distinct_var_args(pl.lhs, tmp_vars)) continue;
                        if (term_contains_sym(ol.lhs, ps) || (ol.is_eq && term_contains_sym(ol.rhs, ps))) continue;
                        if (!vars_subset_of(ol.lhs, tmp_vars) || (ol.is_eq && !vars_subset_of(ol.rhs, tmp_vars))) continue;
                        const uint32_t ow = arena_.weight_of(ol.lhs) + (ol.is_eq ? arena_.weight_of(ol.rhs) : 0u);
                        if (ow > 12u) continue;
                        half_defs[ps].push_back(HalfDef{ci, pl.positive, tmp_vars, ol});
                    }
                }

                std::vector<uint8_t> dead(res_.clauses.size(), 0);
                std::vector<uint8_t> cl_modified(res_.clauses.size(), 0);
                uint32_t pred_elim = 0;
                for (const auto& [ps, hlist] : half_defs) {
                    if (pred_elim >= 48) break;
                    const HalfDef* neg_d = nullptr;
                    const HalfDef* pos_d = nullptr;
                    for (const HalfDef& a : hlist) {
                        if (a.p_pos || dead[a.cid] || cl_modified[a.cid]) continue;
                        for (const HalfDef& b : hlist) {
                            if (!b.p_pos || dead[b.cid] || cl_modified[b.cid] || b.cid == a.cid) continue;
                            if (a.other.is_eq != b.other.is_eq || a.other.positive == b.other.positive) continue;
                            FoSubst ren;
                            for (size_t k = 0; k < b.vars.size(); ++k) ren.bind(b.vars[k], a.vars[k]);
                            FoLit bo = b.other;
                            bo.lhs = fo_apply_match_subst(arena_, bo.lhs, ren);
                            if (bo.is_eq) {
                                bo.rhs = fo_apply_match_subst(arena_, bo.rhs, ren);
                                orient_lit(arena_, bo);
                            }
                            FoLit ao = a.other;
                            if (ao.is_eq) orient_lit(arena_, ao);
                            if (ao.lhs == bo.lhs && ao.rhs == bo.rhs) {
                                neg_d = &a;
                                pos_d = &b;
                                break;
                            }
                        }
                        if (neg_d) break;
                    }
                    if (!neg_d || !pos_d) continue;

                    const FoLit l_pos = neg_d->other;
                    FoLit l_neg = l_pos;
                    l_neg.positive = !l_pos.positive;
                    const std::vector<FoTermId>& dvars = neg_d->vars;
                    const std::vector<uint32_t> orig_when_pos = res_.clause_origins[neg_d->cid];
                    const std::vector<uint32_t> orig_when_neg = res_.clause_origins[pos_d->cid];
                    const uint32_t pid_when_pos = pid_of(neg_d->cid);
                    const uint32_t pid_when_neg = pid_of(pos_d->cid);

                    dead[neg_d->cid] = 1;
                    dead[pos_d->cid] = 1;
                    changed = true;
                    ++pred_elim;

                    for (size_t j = 0; j < res_.clauses.size(); ++j) {
                        if (dead[j]) continue;
                        bool mod = false;
                        std::vector<uint32_t> used_pids;
                        if (proof_) used_pids.push_back(pid_of(j));
                        for (FoLit& l : res_.clauses[j]) {
                            if (l.is_eq || arena_.sym_of(l.lhs) != ps) continue;
                            FoSubst sub;
                            auto args = arena_.args(l.lhs);
                            for (size_t k = 0; k < dvars.size(); ++k) sub.bind(dvars[k], args[k]);
                            const FoLit& tmpl = l.positive ? l_pos : l_neg;
                            FoLit nl = tmpl;
                            nl.lhs = fo_apply_match_subst(arena_, tmpl.lhs, sub);
                            if (nl.is_eq) {
                                nl.rhs = fo_apply_match_subst(arena_, tmpl.rhs, sub);
                                orient_lit(arena_, nl);
                            }
                            res_.clause_origins[j] = merge_origins(
                                res_.clause_origins[j], l.positive ? orig_when_pos : orig_when_neg);
                            if (proof_) used_pids.push_back(l.positive ? pid_when_pos : pid_when_neg);
                            l = nl;
                            mod = true;
                        }
                        if (mod) {
                            cl_modified[j] = 1;
                            if (normalize_clause_lits(arena_, res_.clauses[j])) {
                                dead[j] = 1;
                            } else {
                                if (proof_) {
                                    res_.clause_proof_ids[j] = proof_->record_step(
                                        "resolution", used_pids, res_.clauses[j]);
                                }
                                if (res_.clauses[j].empty()) {
                                    res_.trivially_unsat = true;
                                    res_.unsat_origins = res_.clause_origins[j];
                                    if (proof_) res_.unsat_proof_id = res_.clause_proof_ids[j];
                                    return;
                                }
                            }
                        }
                    }
                }
                if (pred_elim > 0) {
                    std::vector<std::vector<FoLit>> next_cl;
                    std::vector<std::vector<uint32_t>> next_orig;
                    std::vector<uint32_t> next_pid;
                    std::vector<uint8_t> next_seed;
                    next_cl.reserve(res_.clauses.size());
                    next_orig.reserve(res_.clauses.size());
                    if (proof_) next_pid.reserve(res_.clauses.size());
                    next_seed.reserve(res_.clauses.size());
                    for (size_t i = 0; i < res_.clauses.size(); ++i) {
                        if (dead[i]) continue;
                        next_cl.push_back(std::move(res_.clauses[i]));
                        next_orig.push_back(std::move(res_.clause_origins[i]));
                        if (proof_) next_pid.push_back(pid_of(i));
                        next_seed.push_back(is_seed[i]);
                    }
                    res_.clauses = std::move(next_cl);
                    res_.clause_origins = std::move(next_orig);
                    if (proof_) res_.clause_proof_ids = std::move(next_pid);
                    is_seed = std::move(next_seed);
                }

                // Phase B: Bounded 1-vs-N acyclic predicate elimination by flat resolution
                // (eliminates Tseitin `@fo_def_k` & small multi-clause predicate definitions!).
                {
                    std::vector<uint8_t> imp2(nsyms, 0), multi_in_cl(nsyms, 0);
                    std::vector<std::vector<std::pair<size_t, size_t>>> pos_cls(nsyms), neg_cls(nsyms);
                    for (size_t ci = 0; ci < res_.clauses.size(); ++ci) {
                        const auto& cl = res_.clauses[ci];
                        for (size_t li = 0; li < cl.size(); ++li) {
                            const FoLit& l = cl[li];
                            if (l.is_eq) {
                                mark_term_syms_impure(l.lhs, imp2);
                                mark_term_syms_impure(l.rhs, imp2);
                            } else {
                                const FoSymId ps = arena_.sym_of(l.lhs);
                                if (ps < nsyms) {
                                    for (size_t lj = li + 1; lj < cl.size(); ++lj) {
                                        if (!cl[lj].is_eq && arena_.sym_of(cl[lj].lhs) == ps) {
                                            multi_in_cl[ps] = 1;
                                        }
                                    }
                                    if (l.positive) pos_cls[ps].emplace_back(ci, li);
                                    else neg_cls[ps].emplace_back(ci, li);
                                }
                                for (FoTermId a : arena_.args(l.lhs)) mark_term_syms_impure(a, imp2);
                            }
                        }
                    }

                    std::vector<uint8_t> dead2(res_.clauses.size(), 0);
                    std::vector<std::vector<FoLit>> added_cl;
                    std::vector<std::vector<uint32_t>> added_orig;
                    std::vector<uint32_t> added_pid;
                    std::vector<uint8_t> added_seed;
                    uint32_t res_elims = 0;
                    for (uint32_t ps = 0; ps < nsyms && res_elims < 48; ++ps) {
                        const auto& psi = arena_.sym_info(ps);
                        if (!psi.is_pred || psi.is_theory || psi.is_dt_builtin ||
                            imp2[ps] || multi_in_cl[ps]) continue;
                        const auto& plist = pos_cls[ps];
                        const auto& nlist = neg_cls[ps];
                        if (plist.empty() || nlist.empty()) continue;
                        if (plist.size() + nlist.size() > 8) continue;
                        if (plist.size() * nlist.size() > plist.size() + nlist.size()) continue;

                        bool any_dead = false;
                        for (const auto& [ci, _] : plist) if (dead2[ci]) any_dead = true;
                        for (const auto& [ci, _] : nlist) if (dead2[ci]) any_dead = true;
                        if (any_dead) continue;

                        bool pos_all_flat = true;
                        for (const auto& [ci, li] : plist) {
                            if (!has_distinct_var_args(res_.clauses[ci][li].lhs, tmp_vars)) {
                                pos_all_flat = false;
                                break;
                            }
                        }
                        bool neg_all_flat = false;
                        if (!pos_all_flat) {
                            neg_all_flat = true;
                            for (const auto& [ci, li] : nlist) {
                                if (!has_distinct_var_args(res_.clauses[ci][li].lhs, tmp_vars)) {
                                    neg_all_flat = false;
                                    break;
                                }
                            }
                        }
                        if (!pos_all_flat && !neg_all_flat) continue;

                        std::vector<std::vector<FoLit>> cand_cl;
                        std::vector<std::vector<uint32_t>> cand_orig;
                        std::vector<uint32_t> cand_pid;
                        std::vector<uint8_t> cand_seed;
                        bool size_ok = true;
                        for (const auto& [pci, pli] : plist) {
                            for (const auto& [nci, nli] : nlist) {
                                const size_t flat_ci = pos_all_flat ? pci : nci;
                                const size_t flat_li = pos_all_flat ? pli : nli;
                                const size_t oth_ci = pos_all_flat ? nci : pci;
                                const size_t oth_li = pos_all_flat ? nli : pli;

                                const auto& fcl = res_.clauses[flat_ci];
                                const auto& ocl = res_.clauses[oth_ci];
                                if (fcl.size() + ocl.size() - 2 > 12) { size_ok = false; break; }

                                constexpr uint16_t kB1 = 32768u;
                                FoTermId flat_atom_s = arena_.shift_vars(fcl[flat_li].lhs, kB1);
                                FoSubst sub;
                                auto fargs = arena_.args(flat_atom_s);
                                auto oargs = arena_.args(ocl[oth_li].lhs);
                                for (size_t k = 0; k < fargs.size(); ++k) {
                                    sub.bind(fargs[k], oargs[k]);
                                }
                                std::vector<FoLit> rlits;
                                rlits.reserve(fcl.size() + ocl.size() - 2);
                                for (size_t k = 0; k < fcl.size(); ++k) {
                                    if (k == flat_li) continue;
                                    FoLit nl = fcl[k];
                                    nl.lhs = fo_apply_match_subst(arena_, arena_.shift_vars(nl.lhs, kB1), sub);
                                    if (nl.is_eq) nl.rhs = fo_apply_match_subst(arena_, arena_.shift_vars(nl.rhs, kB1), sub);
                                    rlits.push_back(nl);
                                }
                                for (size_t k = 0; k < ocl.size(); ++k) {
                                    if (k == oth_li) continue;
                                    rlits.push_back(ocl[k]);
                                }
                                if (normalize_clause_lits(arena_, rlits)) continue; // tautology
                                std::vector<uint32_t> rorig = merge_origins(res_.clause_origins[pci], res_.clause_origins[nci]);
                                uint32_t rpid = proof_ ? proof_->record_step(
                                                             "resolution", {pid_of(pci), pid_of(nci)}, rlits)
                                                       : kNoProofStep;
                                if (rlits.empty()) {
                                    res_.trivially_unsat = true;
                                    res_.unsat_origins = std::move(rorig);
                                    if (proof_) res_.unsat_proof_id = rpid;
                                    return;
                                }
                                uint32_t rw = 0;
                                for (const FoLit& rl : rlits) {
                                    rw += arena_.weight_of(rl.lhs) + (rl.is_eq ? arena_.weight_of(rl.rhs) : 0u) + 1u;
                                }
                                if (rlits.size() > 12 || rw > 120u) { size_ok = false; break; }
                                cand_cl.push_back(std::move(rlits));
                                cand_orig.push_back(std::move(rorig));
                                if (proof_) cand_pid.push_back(rpid);
                                cand_seed.push_back(static_cast<uint8_t>(is_seed[pci] | is_seed[nci]));
                            }
                            if (!size_ok) break;
                        }
                        if (!size_ok) continue;

                        for (const auto& [ci, _] : plist) dead2[ci] = 1;
                        for (const auto& [ci, _] : nlist) dead2[ci] = 1;
                        for (size_t k = 0; k < cand_cl.size(); ++k) {
                            added_cl.push_back(std::move(cand_cl[k]));
                            added_orig.push_back(std::move(cand_orig[k]));
                            if (proof_) added_pid.push_back(cand_pid[k]);
                            added_seed.push_back(cand_seed[k]);
                        }
                        changed = true;
                        ++res_elims;
                    }
                    if (res_elims > 0) {
                        std::vector<std::vector<FoLit>> next_cl;
                        std::vector<std::vector<uint32_t>> next_orig;
                        std::vector<uint32_t> next_pid;
                        std::vector<uint8_t> next_seed;
                        next_cl.reserve(res_.clauses.size() + added_cl.size());
                        next_orig.reserve(res_.clauses.size() + added_orig.size());
                        if (proof_) next_pid.reserve(res_.clauses.size() + added_pid.size());
                        next_seed.reserve(res_.clauses.size() + added_seed.size());
                        for (size_t i = 0; i < res_.clauses.size(); ++i) {
                            if (dead2[i]) continue;
                            next_cl.push_back(std::move(res_.clauses[i]));
                            next_orig.push_back(std::move(res_.clause_origins[i]));
                            if (proof_) next_pid.push_back(pid_of(i));
                            next_seed.push_back(is_seed[i]);
                        }
                        for (size_t i = 0; i < added_cl.size(); ++i) {
                            next_cl.push_back(std::move(added_cl[i]));
                            next_orig.push_back(std::move(added_orig[i]));
                            if (proof_) next_pid.push_back(added_pid[i]);
                            next_seed.push_back(added_seed[i]);
                        }
                        res_.clauses = std::move(next_cl);
                        res_.clause_origins = std::move(next_orig);
                        if (proof_) res_.clause_proof_ids = std::move(next_pid);
                        is_seed = std::move(next_seed);
                    }
                }
            }

            // 6. Pure Predicate Elimination (equisatisfiable for UNSAT proving;
            //    NEVER eliminates interpreted theory predicates or DT testers!).
            {
                const uint32_t nsyms = arena_.num_syms();
                std::vector<uint8_t> pos_seen(nsyms, 0), neg_seen(nsyms, 0), impure(nsyms, 0);
                for (const auto& cl : res_.clauses) {
                    for (const FoLit& l : cl) {
                        if (l.is_eq) {
                            mark_term_syms_impure(l.lhs, impure);
                            mark_term_syms_impure(l.rhs, impure);
                        } else {
                            const FoSymId psym = arena_.sym_of(l.lhs);
                            if (psym < nsyms) {
                                if (l.positive) pos_seen[psym] = 1;
                                else neg_seen[psym] = 1;
                            }
                            for (FoTermId a : arena_.args(l.lhs)) {
                                mark_term_syms_impure(a, impure);
                            }
                        }
                    }
                }
                std::vector<uint8_t> is_pure(nsyms, 0);
                bool any_pure = false;
                for (uint32_t s = 0; s < nsyms; ++s) {
                    const auto& si = arena_.sym_info(s);
                    if (si.is_pred && !si.is_theory && !si.is_dt_builtin && !impure[s] &&
                        (pos_seen[s] != neg_seen[s])) {
                        is_pure[s] = 1;
                        any_pure = true;
                    }
                }
                if (any_pure) {
                    changed = true;
                    std::vector<std::vector<FoLit>> next_cl;
                    std::vector<std::vector<uint32_t>> next_orig;
                    std::vector<uint32_t> next_pid;
                    std::vector<uint8_t> next_seed;
                    next_cl.reserve(res_.clauses.size());
                    next_orig.reserve(res_.clauses.size());
                    if (proof_) next_pid.reserve(res_.clauses.size());
                    next_seed.reserve(res_.clauses.size());
                    for (size_t i = 0; i < res_.clauses.size(); ++i) {
                        bool drop = false;
                        for (const FoLit& l : res_.clauses[i]) {
                            if (!l.is_eq && is_pure[arena_.sym_of(l.lhs)]) {
                                drop = true;
                                break;
                            }
                        }
                        if (!drop) {
                            next_cl.push_back(std::move(res_.clauses[i]));
                            next_orig.push_back(std::move(res_.clause_origins[i]));
                            if (proof_) next_pid.push_back(pid_of(i));
                            next_seed.push_back(is_seed[i]);
                        }
                    }
                    res_.clauses = std::move(next_cl);
                    res_.clause_origins = std::move(next_orig);
                    if (proof_) res_.clause_proof_ids = std::move(next_pid);
                    is_seed = std::move(next_seed);
                }
            }

            // 7. Bounded Equality-Sound First-Order Blocked Clause Elimination (BCE):
            //    Eliminates blocked clauses on uninterpreted predicates using flat-argument
            //    resolvent tautology checks (100% sound with equality, DT, and theories!).
            if (res_.clauses.size() >= 2 && res_.clauses.size() <= 4000) {
                const uint32_t nsyms = arena_.num_syms();
                std::vector<uint8_t> impure(nsyms, 0);
                std::vector<std::vector<uint32_t>> pos_occs(nsyms), neg_occs(nsyms);
                for (size_t ci = 0; ci < res_.clauses.size(); ++ci) {
                    const auto& cl = res_.clauses[ci];
                    for (const FoLit& l : cl) {
                        if (l.is_eq) {
                            mark_term_syms_impure(l.lhs, impure);
                            mark_term_syms_impure(l.rhs, impure);
                        } else {
                            const FoSymId ps = arena_.sym_of(l.lhs);
                            if (ps < nsyms) {
                                auto& vec = l.positive ? pos_occs[ps] : neg_occs[ps];
                                if (vec.empty() || vec.back() != ci) vec.push_back(static_cast<uint32_t>(ci));
                            }
                            for (FoTermId a : arena_.args(l.lhs)) mark_term_syms_impure(a, impure);
                        }
                    }
                }

                std::vector<uint8_t> dead(res_.clauses.size(), 0);
                uint32_t checks_left = 8000;
                uint32_t bce_dropped = 0;
                std::vector<FoLit> res_lits;
                constexpr uint16_t kB1 = 32768u;

                for (size_t ci = 0; ci < res_.clauses.size() && checks_left > 0; ++ci) {
                    if (dead[ci]) continue;
                    const auto& cl = res_.clauses[ci];
                    for (size_t li = 0; li < cl.size() && checks_left > 0; ++li) {
                        const FoLit& l = cl[li];
                        if (l.is_eq) continue;
                        const FoSymId ps = arena_.sym_of(l.lhs);
                        const auto& psi = arena_.sym_info(ps);
                        if (!psi.is_pred || psi.is_theory || psi.is_dt_builtin || impure[ps]) continue;

                        bool unique_in_cl = true;
                        for (size_t k = 0; k < cl.size(); ++k) {
                            if (k != li && !cl[k].is_eq && arena_.sym_of(cl[k].lhs) == ps) {
                                unique_in_cl = false;
                                break;
                            }
                        }
                        if (!unique_in_cl) continue;

                        const auto& opp_list = l.positive ? neg_occs[ps] : pos_occs[ps];
                        if (opp_list.size() > 32) continue;

                        bool all_taut = true;
                        FoTermId li_atom_s = arena_.shift_vars(l.lhs, kB1);
                        const uint16_t ar = arena_.arity_of(li_atom_s);

                        for (uint32_t cj : opp_list) {
                            if (cj == ci || dead[cj]) continue;
                            const auto& dcl = res_.clauses[cj];
                            for (size_t lj = 0; lj < dcl.size(); ++lj) {
                                const FoLit& dl = dcl[lj];
                                if (dl.is_eq || dl.positive == l.positive || arena_.sym_of(dl.lhs) != ps) continue;
                                if (checks_left == 0) { all_taut = false; break; }
                                --checks_left;

                                FoSubst sub;
                                std::array<uint8_t, 16> is_bound_pos{};
                                std::vector<uint8_t> big_bound;
                                if (ar > is_bound_pos.size()) big_bound.assign(ar, 0);
                                auto set_bound = [&](uint16_t m) {
                                    if (ar <= is_bound_pos.size()) is_bound_pos[m] = 1;
                                    else big_bound[m] = 1;
                                };
                                auto get_bound = [&](uint16_t m) noexcept {
                                    return (ar <= is_bound_pos.size()) ? is_bound_pos[m] : big_bound[m];
                                };

                                const uint32_t off_i = arena_.node(li_atom_s).args_offset;
                                const uint32_t off_j = arena_.node(dl.lhs).args_offset;
                                for (uint16_t m = 0; m < ar; ++m) {
                                    FoTermId ai = arena_.arg_at(off_i, m);
                                    FoTermId aj = arena_.arg_at(off_j, m);
                                    FoTermId existing = kNullTerm;
                                    if (is_var(ai) && !sub.find_val(ai, existing)) {
                                        sub.bind(ai, aj);
                                        set_bound(m);
                                    }
                                }

                                res_lits.clear();
                                res_lits.reserve(cl.size() + dcl.size() + ar);
                                for (uint16_t m = 0; m < ar; ++m) {
                                    if (get_bound(m)) continue;
                                    FoTermId ai_sub = fo_apply_match_subst(arena_, arena_.arg_at(off_i, m), sub);
                                    FoTermId aj = arena_.arg_at(off_j, m);
                                    if (ai_sub != aj) {
                                        FoLit neq{false, true, ai_sub, aj};
                                        orient_lit(arena_, neq);
                                        res_lits.push_back(neq);
                                    }
                                }
                                for (size_t k = 0; k < cl.size(); ++k) {
                                    if (k == li) continue;
                                    FoLit nl = cl[k];
                                    nl.lhs = fo_apply_match_subst(arena_, arena_.shift_vars(nl.lhs, kB1), sub);
                                    if (nl.is_eq) {
                                        nl.rhs = fo_apply_match_subst(arena_, arena_.shift_vars(nl.rhs, kB1), sub);
                                        orient_lit(arena_, nl);
                                    }
                                    res_lits.push_back(nl);
                                }
                                for (size_t k = 0; k < dcl.size(); ++k) {
                                    if (k == lj) continue;
                                    FoLit nl = dcl[k];
                                    if (nl.is_eq) orient_lit(arena_, nl);
                                    res_lits.push_back(nl);
                                }
                                if (!is_direct_tautology(res_lits)) {
                                    all_taut = false;
                                    break;
                                }
                            }
                            if (!all_taut) break;
                        }
                        if (all_taut) {
                            dead[ci] = 1;
                            changed = true;
                            ++bce_dropped;
                            break;
                        }
                    }
                }
                if (bce_dropped > 0) {
                    std::vector<std::vector<FoLit>> next_cl;
                    std::vector<std::vector<uint32_t>> next_orig;
                    std::vector<uint32_t> next_pid;
                    std::vector<uint8_t> next_seed;
                    next_cl.reserve(res_.clauses.size());
                    next_orig.reserve(res_.clauses.size());
                    if (proof_) next_pid.reserve(res_.clauses.size());
                    next_seed.reserve(res_.clauses.size());
                    for (size_t i = 0; i < res_.clauses.size(); ++i) {
                        if (dead[i]) continue;
                        next_cl.push_back(std::move(res_.clauses[i]));
                        next_orig.push_back(std::move(res_.clause_origins[i]));
                        if (proof_) next_pid.push_back(pid_of(i));
                        next_seed.push_back(is_seed[i]);
                    }
                    res_.clauses = std::move(next_cl);
                    res_.clause_origins = std::move(next_orig);
                    if (proof_) res_.clause_proof_ids = std::move(next_pid);
                    is_seed = std::move(next_seed);
                }
            }

            if (!changed || res_.clauses.empty()) break;
        }

        // 8. Bounded Subterm Abstraction on mixed UF + Arithmetic clauses (post-fixpoint):
        //    Selectively abstracts `f(t_arith)` -> `v != t_arith ∨ f(v)` (strictly bounded).
        if (opts_.enable_subterm_abstraction && arith.has_uf_and_arith()) {
            uint32_t abs_clauses = 0;
            constexpr uint32_t kMaxAbsClauses = 256;
            for (size_t i = 0; i < res_.clauses.size() && abs_clauses < kMaxAbsClauses; ++i) {
                auto& cl = res_.clauses[i];
                if (arith.abstract_clause_subterms(arena_, cl, /*max_abs=*/2, /*max_lits=*/6,
                                                   &res_.subterm_abstractions)) {
                    normalize_clause_lits(arena_, cl, &arith, /*shield_abstraction=*/true);
                    if (proof_) {
                        res_.clause_proof_ids[i] = proof_->record_step(
                            "subterm_abstraction", {pid_of(i)}, cl);
                    }
                    ++abs_clauses;
                }
            }
        }

        res_.seed_clauses.clear();
        for (size_t i = 0; i < is_seed.size(); ++i) {
            if (is_seed[i]) res_.seed_clauses.push_back(static_cast<uint32_t>(i));
        }
        // Fallback for CNF problems whose negated conjectures have free variables (e.g. TPTP CNF):
        // mark all-negative clauses as conjecture seeds when explicit seeds are scarce!
        if (res_.seed_clauses.size() < 4) {
            std::vector<uint32_t> neg_cands;
            for (size_t i = 0; i < res_.clauses.size(); ++i) {
                if (is_seed[i] || res_.clauses[i].empty()) continue;
                bool all_neg = true;
                for (const FoLit& l : res_.clauses[i]) {
                    if (l.positive) { all_neg = false; break; }
                }
                if (all_neg) neg_cands.push_back(static_cast<uint32_t>(i));
            }
            if (neg_cands.size() <= 32) {
                for (uint32_t ci : neg_cands) res_.seed_clauses.push_back(ci);
            } else {
                for (uint32_t ci : neg_cands) {
                    if (res_.clauses[ci].size() == 1) res_.seed_clauses.push_back(ci);
                }
            }
        }
    }

    Theory& th_;
    FoTermArena& arena_;
    FoClausifyResult& res_;
    TimeoutHandler* timeout_ = nullptr;
    FoClausifyOptions opts_;
    FoProofRecorder* proof_ = nullptr;
    std::unordered_map<const Sort*, FoSortId> sort_map_;
    std::unordered_map<const FunctionSymbol*, FoSymId> sym_map_;
    std::unordered_map<const Term*, FoSymId> const_sym_map_;
    std::unordered_map<NumConstKey, FoSymId, NumConstKeyHash> num_const_map_;
    std::vector<Sort*> seen_dt_sorts_;
    bool has_theory_ = false;
    bool has_inductive_sort_ = false;
    bool has_bool_proxy_ = false;
    bool clause_limit_hit_ = false;
    bool sat_incomplete_ = false;
    uint32_t bool_expand_budget_ = 32;
    FoSortId bool_proxy_sort_ = 0;
    FoSymId bool_true_sym_ = 0;
    FoSymId bool_false_sym_ = 0;
    uint32_t current_origin_ = kNoOrigin;
    uint64_t sk_ctr_ = 0;
    uint64_t def_ctr_ = 0;
    uint64_t const_ctr_ = 0;
};

} // namespace

FoClausifyResult clausify_for_fo(Theory& th,
                                 std::span<Term* const> assertions,
                                 FoTermArena& arena,
                                 TimeoutHandler* timeout,
                                 FoClausifyOptions opts,
                                 FoProofRecorder* proof) {
    FoClausifyResult res;
    FoClausifier cl(th, arena, res, timeout, opts, proof);
    if (!cl.run(assertions)) {
        res.eligible = false;
    }
    return res;
}

FoFormulaSineResult select_formula_sine_indices(Theory& th,
                                                std::span<Term* const> assertions,
                                                double tolerance,
                                                uint32_t depth_limit,
                                                bool strong_seeds_only) {
    FoFormulaSineResult res;
    const size_t n = assertions.size();
    if (n <= 80) {
        res.selected_indices.resize(n);
        for (size_t i = 0; i < n; ++i) res.selected_indices[i] = static_cast<uint32_t>(i);
        res.filtered = false;
        return res;
    }

    std::unordered_map<const FunctionSymbol*, uint32_t> sym_to_id;
    std::unordered_map<const FunctionSymbol*, std::vector<uint32_t>> def_body_syms;

    auto is_sine_sym = [](const FunctionSymbol* fn) noexcept -> bool {
        if (!fn) return false;
        if (fn->is_constructor() || fn->is_selector() || fn->is_tester()) return true;
        if (fn->is_intern()) return false;
        return true;
    };

    auto intern_sym = [&](const FunctionSymbol* fn) -> uint32_t {
        auto [it, ins] = sym_to_id.emplace(fn, static_cast<uint32_t>(sym_to_id.size()));
        return it->second;
    };

    auto collect_term_syms = [&](const Term* root, std::vector<uint32_t>& out,
                                 std::unordered_set<const FunctionSymbol*>& def_guard) {
        if (!root) return;
        std::unordered_set<const Term*> vis;
        std::vector<const Term*> stk{root};
        while (!stk.empty()) {
            const Term* t = stk.back();
            stk.pop_back();
            if (!t || !vis.insert(t).second) continue;
            switch (t->kind()) {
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
                case TermKind::Application: {
                    const auto* app = t->as_app();
                    const FunctionSymbol* fn = app->function();
                    if (is_sine_sym(fn)) {
                        if (fn->is_defined() && fn->definition()) {
                            auto dit = def_body_syms.find(fn);
                            if (dit != def_body_syms.end()) {
                                for (uint32_t sid : dit->second) out.push_back(sid);
                            } else if (def_guard.insert(fn).second) {
                                std::vector<uint32_t> body_s;
                                // Walk definition body iteratively
                                std::unordered_set<const Term*> dvis;
                                std::vector<const Term*> dstk{fn->definition()};
                                while (!dstk.empty()) {
                                    const Term* dt = dstk.back();
                                    dstk.pop_back();
                                    if (!dt || !dvis.insert(dt).second) continue;
                                    if (dt->is_annotated()) dstk.push_back(dt->as_annot()->subterm());
                                    else if (dt->is_quantified()) dstk.push_back(dt->as_quant()->subformula());
                                    else if (dt->is_let()) {
                                        for (Term* lv : dt->as_let()->values()) dstk.push_back(lv);
                                        dstk.push_back(dt->as_let()->subterm());
                                    } else if (dt->is_match()) {
                                        dstk.push_back(dt->as_match()->data_term());
                                        for (const auto& mc : dt->as_match()->cases()) dstk.push_back(mc.body);
                                    } else if (dt->is_application()) {
                                        const auto* dapp = dt->as_app();
                                        if (is_sine_sym(dapp->function())) {
                                            body_s.push_back(intern_sym(dapp->function()));
                                        }
                                        for (Term* dp : dapp->parameters()) dstk.push_back(dp);
                                    }
                                }
                                std::sort(body_s.begin(), body_s.end());
                                body_s.erase(std::unique(body_s.begin(), body_s.end()), body_s.end());
                                for (uint32_t sid : body_s) out.push_back(sid);
                                def_body_syms.emplace(fn, std::move(body_s));
                                def_guard.erase(fn);
                            }
                        } else {
                            out.push_back(intern_sym(fn));
                        }
                    }
                    for (Term* p : app->parameters()) stk.push_back(p);
                    break;
                }
                default:
                    break;
            }
        }
        std::sort(out.begin(), out.end());
        out.erase(std::unique(out.begin(), out.end()), out.end());
    };

    std::vector<std::vector<uint32_t>> assert_syms(n);
    std::vector<uint8_t> is_large_dist(n, 0);
    std::vector<uint32_t> strong_seeds;
    std::vector<uint32_t> qf_seeds;
    std::vector<uint32_t> bool_flag_units;
    std::unordered_set<const FunctionSymbol*> def_guard;

    auto is_unit_bool_flag = [](const Term* a) noexcept -> bool {
        if (!a || !a->is_application()) return false;
        const auto* app = a->as_app();
        if (app->function()->is_intern() && app->function()->name() == smtlib::NOT &&
            app->num_params() == 1) {
            a = unwrap_annot(app->parameters()[0]);
            if (!a || !a->is_application()) return false;
            app = a->as_app();
        }
        return !app->function()->is_intern() && app->num_params() == 0 &&
               app->sort()->real_sort()->is_bool_sort();
    };

    for (size_t i = 0; i < n; ++i) {
        Term* a = assertions[i];
        if (!a) continue;
        a = unwrap_annot(a);
        if (is_large_top_distinct(a)) {
            is_large_dist[i] = 1;
            continue;
        }
        collect_term_syms(a, assert_syms[i], def_guard);
        if (is_strong_conjecture_assertion(th, a)) {
            strong_seeds.push_back(static_cast<uint32_t>(i));
        } else if (!term_contains_quantifier(a)) {
            qf_seeds.push_back(static_cast<uint32_t>(i));
            if (is_unit_bool_flag(a)) {
                bool_flag_units.push_back(static_cast<uint32_t>(i));
            }
        }
    }

    std::vector<uint32_t> seeds;
    // Recognize unit negative universal clauses `(forall (...) (not <atom>))` as CNF negated-conjecture
    // seeds when no compound strong conjecture exists (e.g. TPTP CNF problems like ALG373-1.p!).
    if (strong_seeds.empty()) {
        std::vector<uint32_t> neg_unit_seeds;
        for (size_t i = 0; i < n; ++i) {
            if (is_large_dist[i] || !assertions[i]) continue;
            Term* a = unwrap_annot(assertions[i]);
            bool had_forall = false;
            while (a && a->is_quantified() && a->as_quant()->is_forall()) {
                had_forall = true;
                a = unwrap_annot(a->as_quant()->subformula());
            }
            if (had_forall && a && a->is_application() && a->as_app()->function()->name() == smtlib::NOT) {
                neg_unit_seeds.push_back(static_cast<uint32_t>(i));
            }
        }
        if (!neg_unit_seeds.empty() && neg_unit_seeds.size() <= 16) {
            strong_seeds = std::move(neg_unit_seeds);
        }
    }
    if (strong_seeds_only && !strong_seeds.empty()) {
        seeds = strong_seeds;
        // Include tiny global Bool activation flags (e.g. Boogie/Verus `(assert fuel_active)`):
        // without them, flag-guarded background axioms `(=> flag (forall ...))` cannot fire!
        if (!bool_flag_units.empty() && bool_flag_units.size() <= 16) {
            seeds.insert(seeds.end(), bool_flag_units.begin(), bool_flag_units.end());
        }
    } else {
        seeds = strong_seeds;
        seeds.insert(seeds.end(), qf_seeds.begin(), qf_seeds.end());
    }
    // If no ground/conjecture seeds exist (e.g. non-ground CNF), fall back to all-negative assertions.
    if (seeds.empty()) {
        for (size_t i = 0; i < n; ++i) {
            if (is_large_dist[i] || !assertions[i]) continue;
            Term* a = unwrap_annot(assertions[i]);
            while (a && a->is_quantified() && a->as_quant()->is_forall()) {
                a = unwrap_annot(a->as_quant()->subformula());
            }
            if (a && a->is_application() && a->as_app()->function()->name() == smtlib::NOT) {
                seeds.push_back(static_cast<uint32_t>(i));
            }
        }
    }
    const uint32_t nsyms = static_cast<uint32_t>(sym_to_id.size());
    if (seeds.empty() || nsyms == 0) {
        res.selected_indices.resize(n);
        for (size_t i = 0; i < n; ++i) res.selected_indices[i] = static_cast<uint32_t>(i);
        res.filtered = false;
        return res;
    }

    std::vector<uint32_t> gen(nsyms, 0u);
    for (size_t i = 0; i < n; ++i) {
        if (is_large_dist[i]) continue;
        for (uint32_t s : assert_syms[i]) ++gen[s];
    }

    std::vector<std::vector<uint32_t>> triggers(nsyms);
    std::vector<uint8_t> selected(n, 0);
    for (size_t i = 0; i < n; ++i) {
        if (is_large_dist[i] || !assertions[i]) continue;
        if (assert_syms[i].empty()) {
            selected[i] = 1;
            continue;
        }
        uint32_t min_g = UINT32_MAX;
        for (uint32_t s : assert_syms[i]) min_g = std::min(min_g, gen[s]);
        const double thresh = tolerance * static_cast<double>(min_g);
        for (uint32_t s : assert_syms[i]) {
            if (static_cast<double>(gen[s]) <= thresh) {
                triggers[s].push_back(static_cast<uint32_t>(i));
            }
        }
    }

    std::vector<uint8_t> sym_visited(nsyms, 0);
    std::queue<std::pair<uint32_t, uint32_t>> q;
    for (uint32_t si : seeds) {
        if (si >= n || selected[si]) continue;
        selected[si] = 1;
        for (uint32_t s : assert_syms[si]) {
            if (!sym_visited[s]) {
                sym_visited[s] = 1;
                q.emplace(s, 0u);
            }
        }
    }

    while (!q.empty()) {
        auto [sym, d] = q.front();
        q.pop();
        if (d >= depth_limit) continue;
        for (uint32_t ai : triggers[sym]) {
            if (selected[ai]) continue;
            selected[ai] = 1;
            for (uint32_t ns : assert_syms[ai]) {
                if (!sym_visited[ns]) {
                    sym_visited[ns] = 1;
                    q.emplace(ns, d + 1);
                }
            }
        }
    }

    // Collect active symbols from selected assertions, then attach any giant `(distinct ...)`
    // assertion that shares >= 2 active arguments (without polluting the BFS!).
    std::vector<uint8_t> active_sym(nsyms, 0);
    for (size_t i = 0; i < n; ++i) {
        if (!selected[i]) continue;
        for (uint32_t s : assert_syms[i]) active_sym[s] = 1;
    }
    std::vector<uint32_t> arg_syms;
    for (size_t i = 0; i < n; ++i) {
        if (!is_large_dist[i]) continue;
        const auto* app = unwrap_annot(assertions[i])->as_app();
        uint32_t hit_args = 0;
        for (Term* p : app->parameters()) {
            arg_syms.clear();
            collect_term_syms(p, arg_syms, def_guard);
            bool any_hit = false;
            for (uint32_t s : arg_syms) {
                if (s < nsyms && active_sym[s]) { any_hit = true; break; }
            }
            if (any_hit && ++hit_args >= 2) {
                selected[i] = 1;
                break;
            }
        }
    }

    res.selected_indices.reserve(n);
    for (size_t i = 0; i < n; ++i) {
        if (selected[i]) res.selected_indices.push_back(static_cast<uint32_t>(i));
    }
    if (res.selected_indices.empty() || res.selected_indices.size() >= n) {
        res.selected_indices.resize(n);
        for (size_t i = 0; i < n; ++i) res.selected_indices[i] = static_cast<uint32_t>(i);
        res.filtered = false;
        return res;
    }
    res.filtered = true;
    return res;
}

bool apply_sine_filter(const FoTermArena& arena,
                       const std::vector<std::vector<FoLit>>& all_clauses,
                       const std::vector<std::vector<uint32_t>>& all_origins,
                       const std::vector<uint32_t>& seed_indices,
                       std::vector<std::vector<FoLit>>& out_filtered,
                       std::vector<std::vector<uint32_t>>& out_origins,
                       std::vector<uint32_t>& out_seed_indices,
                       double tolerance,
                       uint32_t depth_limit,
                       const std::vector<uint32_t>* all_proof_ids,
                       std::vector<uint32_t>* out_proof_ids) {
    out_seed_indices.clear();
    out_origins.clear();
    if (out_proof_ids) out_proof_ids->clear();
    const size_t nc = all_clauses.size();
    if (nc <= 150) return false;

    const uint32_t nsyms = arena.num_syms();
    if (nsyms == 0) return false;

    std::vector<uint32_t> eff_seeds = seed_indices;
    if (eff_seeds.size() < 8) {
        for (size_t ci = 0; ci < nc; ++ci) {
            bool all_neg = !all_clauses[ci].empty();
            for (const FoLit& l : all_clauses[ci]) {
                if (l.positive) { all_neg = false; break; }
            }
            if (all_neg) eff_seeds.push_back(static_cast<uint32_t>(ci));
        }
    }
    if (eff_seeds.empty()) return false;

    std::vector<uint8_t> is_seed_flag(nc, 0);
    for (uint32_t sci : eff_seeds) {
        if (sci < nc) is_seed_flag[sci] = 1;
    }

    std::vector<std::vector<FoSymId>> clause_syms(nc);
    std::vector<uint32_t> gen(nsyms, 0u);
    for (size_t ci = 0; ci < nc; ++ci) {
        auto& syms = clause_syms[ci];
        for (const FoLit& l : all_clauses[ci]) {
            arena.collect_syms(l.lhs, syms);
            if (l.is_eq) arena.collect_syms(l.rhs, syms);
        }
        for (FoSymId s : syms) ++gen[s];
    }

    std::vector<std::vector<uint32_t>> triggers(nsyms);
    std::vector<uint8_t> selected(nc, 0);
    for (size_t ci = 0; ci < nc; ++ci) {
        if (clause_syms[ci].empty()) {
            selected[ci] = 1;
            continue;
        }
        uint32_t min_g = UINT32_MAX;
        for (FoSymId s : clause_syms[ci]) min_g = std::min(min_g, gen[s]);
        const double thresh = tolerance * static_cast<double>(min_g);
        for (FoSymId s : clause_syms[ci]) {
            if (static_cast<double>(gen[s]) <= thresh) {
                triggers[s].push_back(static_cast<uint32_t>(ci));
            }
        }
    }

    std::vector<uint8_t> sym_visited(nsyms, 0);
    std::queue<std::pair<FoSymId, uint32_t>> q;
    for (uint32_t sci : eff_seeds) {
        if (sci >= nc) continue;
        selected[sci] = 1;
        for (FoSymId s : clause_syms[sci]) {
            if (!sym_visited[s]) {
                sym_visited[s] = 1;
                q.emplace(s, 0u);
            }
        }
    }

    while (!q.empty()) {
        auto [sym, d] = q.front();
        q.pop();
        if (d >= depth_limit) continue;
        for (uint32_t ci : triggers[sym]) {
            if (selected[ci]) continue;
            selected[ci] = 1;
            for (FoSymId ns : clause_syms[ci]) {
                if (!sym_visited[ns]) {
                    sym_visited[ns] = 1;
                    q.emplace(ns, d + 1);
                }
            }
        }
    }

    out_filtered.clear();
    out_filtered.reserve(nc);
    out_origins.reserve(nc);
    if (out_proof_ids) out_proof_ids->reserve(nc);
    for (size_t ci = 0; ci < nc; ++ci) {
        if (selected[ci]) {
            if (is_seed_flag[ci]) {
                out_seed_indices.push_back(static_cast<uint32_t>(out_filtered.size()));
            }
            out_filtered.push_back(all_clauses[ci]);
            if (ci < all_origins.size()) out_origins.push_back(all_origins[ci]);
            else out_origins.emplace_back();
            if (out_proof_ids) {
                if (all_proof_ids && ci < all_proof_ids->size()) {
                    out_proof_ids->push_back((*all_proof_ids)[ci]);
                } else {
                    out_proof_ids->push_back(kNoProofStep);
                }
            }
        }
    }
    if (out_filtered.empty() || out_filtered.size() >= nc) {
        out_filtered.clear();
        out_origins.clear();
        out_seed_indices.clear();
        if (out_proof_ids) out_proof_ids->clear();
        return false;
    }
    return true;
}

} // namespace helix::fo
