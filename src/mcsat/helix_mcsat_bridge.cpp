#include "mcsat/helix_mcsat_bridge.hpp"

#include "mcsat/ff_poly.hpp"
#include "logic/print_term.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"

#include <poly/algebraic_number.h>
#include <poly/assignment.h>
#include <poly/integer.h>
#include <poly/monomial.h>
#include <poly/polynomial.h>
#include <poly/polynomial_context.h>
#include <poly/upolynomial.h>
#include <poly/variable_db.h>
#include <poly/variable_order.h>

#include <algorithm>
#include <cassert>
#include <sstream>

namespace helix::mcsat {

namespace {

bool is_supported_sort(Sort* s, int depth = 0) noexcept {
    if (!s || depth > 16) return false;
    Sort* rs = s->real_sort();
    if (rs->is_bool_sort() || rs->is_int_sort() || rs->is_real_sort() || rs->is_finite_field_sort()) {
        return true;
    }
    if (rs->is_array_sort()) {
        return is_supported_sort(rs->args()[0], depth + 1) &&
               is_supported_sort(rs->args()[1], depth + 1);
    }
    return !rs->is_internal() && !rs->is_datatype_sort();
}

uint32_t array_sort_depth(Sort* s, int guard = 0) noexcept {
    if (!s || guard > 16) return 0;
    Sort* rs = s->real_sort();
    if (!rs->is_array_sort()) return 0;
    return 1 + std::max(array_sort_depth(rs->args()[0], guard + 1),
                        array_sort_depth(rs->args()[1], guard + 1));
}

bool is_supported_symbol(FunctionSymbol* fn) noexcept {
    if (fn->is_defined()) return true;
    if (fn->is_constructor() || fn->is_selector() || fn->is_tester()) return false;
    if (fn->is_uninterpreted()) return true;
    std::string_view nm = fn->name();
    if (nm == smtlib::CONST_SYM && fn->num_params() == 1 &&
        fn->return_sort()->real_sort()->is_array_sort()) {
        return true;
    }
    return nm == "true" || nm == "false" ||
           nm == smtlib::NOT || nm == smtlib::AND || nm == smtlib::OR ||
           nm == smtlib::XOR || nm == smtlib::IMPLIES ||
           nm == smtlib::EQUALS || nm == smtlib::DISTINCT || nm == smtlib::ITE ||
           nm == smtlib::SELECT || nm == smtlib::STORE ||
           nm == smtlib::PLUS || nm == smtlib::MINUS || nm == smtlib::MUL ||
           nm == smtlib::DIVIDE || nm == smtlib::DIV || nm == smtlib::MOD ||
           nm == smtlib::ABS || nm == smtlib::TO_REAL || nm == smtlib::TO_INT ||
           nm == smtlib::IS_INT || nm == smtlib::LT || nm == smtlib::LEQ ||
           nm == smtlib::GT || nm == smtlib::GEQ || nm == smtlib::DIVISIBLE ||
           nm == smtlib::FF_ADD || nm == smtlib::FF_MUL || nm == smtlib::FF_NEG ||
           nm == smtlib::FF_SUB || nm == smtlib::FF_BITSUM;
}

bool is_numeric_const_term(const Term* t,
                           const std::unordered_set<const TermVariable*>* const_vars = nullptr,
                           int depth = 0) noexcept {
    if (!t || depth > 32) return false;
    while (t->is_annotated()) t = t->as_annot()->subterm();
    if (t->is_constant()) return true;
    if (t->is_variable()) {
        return const_vars && const_vars->count(t->as_var()) > 0;
    }
    if (t->is_application()) {
        const auto* app = t->as_app();
        FunctionSymbol* fn = app->function();
        if (fn->is_defined() && fn->definition() && app->num_params() == 0) {
            return is_numeric_const_term(fn->definition(), nullptr, depth + 1);
        }
        std::string_view nm = fn->name();
        if (nm == smtlib::MINUS && app->num_params() == 1) {
            return is_numeric_const_term(app->param(0), const_vars, depth + 1);
        }
        if (nm == smtlib::TO_REAL && app->num_params() == 1) {
            return is_numeric_const_term(app->param(0), const_vars, depth + 1);
        }
        if ((nm == smtlib::DIVIDE || nm == smtlib::PLUS || nm == smtlib::MINUS || nm == smtlib::MUL) &&
            app->num_params() >= 2) {
            for (Term* p : app->parameters()) {
                if (!is_numeric_const_term(p, const_vars, depth + 1)) return false;
            }
            return true;
        }
    }
    return false;
}

} // namespace

HelixMcsatBridge::HelixMcsatBridge(Theory& th, LogProxy& logger, TerminationRequest* term_req)
    : th_(th), logger_(logger), solver_(term_req) {}

bool HelixMcsatBridge::can_handle(const Theory& th,
                                  std::span<Term* const> assertions,
                                  std::span<Term* const> assumptions,
                                  std::string_view mode) {
    if (mode == "off") return false;
    if (!th.has_logic()) return false;

    const Logics& l = th.logic();
    const std::string& lname = l.name();

    const bool is_all_logic = (lname == "ALL" || lname == "QF_ALL");
    const bool is_ff_logic = l.is_finite_field() && !l.is_quantified() && !is_all_logic &&
                             !l.is_bit_vector() && !l.is_datatype() && !l.is_string();
    const bool is_nl_logic =
        (lname == "QF_NRA" || lname == "QF_NIA" || lname == "QF_NIRA" ||
         lname == "QF_UFNRA" || lname == "QF_UFNIA" || lname == "QF_UFNIRA" ||
         lname == "QF_ANRA" || lname == "QF_ANIA" || lname == "QF_ANIRA" ||
         lname == "QF_AUFNRA" || lname == "QF_AUFNIA" || lname == "QF_AUFNIRA" ||
         is_ff_logic);
    const bool is_lin_or_uf_ax_logic =
        (lname == "QF_LRA" || lname == "QF_LIA" || lname == "QF_LIRA" ||
         lname == "QF_IDL" || lname == "QF_RDL" ||
         lname == "QF_UF" || lname == "QF_AX" ||
         lname == "QF_UFLIA" || lname == "QF_UFLRA" || lname == "QF_UFLIRA" ||
         lname == "QF_UFIDL" || lname == "QF_UFRDL" ||
         lname == "QF_ALIA" || lname == "QF_ALRA" ||
         lname == "QF_AUFLIA" || lname == "QF_AUFLRA" || lname == "QF_AUFLIRA");

    if (mode == "auto") {
        if (!is_nl_logic && !is_all_logic) return false;
    } else if (mode == "on") {
        if (!is_nl_logic && !is_lin_or_uf_ax_logic && !is_all_logic) return false;
    } else {
        return false;
    }

    if (l.is_quantified() && !is_all_logic) return false;
    if ((l.is_bit_vector() || l.is_datatype() || l.is_string()) && !is_all_logic) {
        return false;
    }

    bool saw_arith = false;
    bool saw_ff = false;
    std::unordered_set<const Term*> visited;
    std::vector<const Term*> stk;
    for (Term* t : assertions) stk.push_back(t);
    for (Term* t : assumptions) stk.push_back(t);

    // First pass: validate all reachable symbols and sorts (including defined-function bodies).
    while (!stk.empty()) {
        const Term* t = stk.back();
        stk.pop_back();
        if (!t || !visited.insert(t).second) continue;

        if (!is_supported_sort(t->sort())) return false;
        Sort* trs = t->sort()->real_sort();
        if (trs->is_int_sort() || trs->is_real_sort()) {
            saw_arith = true;
        } else if (trs->is_finite_field_sort()) {
            saw_ff = true;
        }

        if (t->is_quantified() || t->is_lambda() || t->is_match()) return false;
        if (t->is_annotated()) {
            stk.push_back(t->as_annot()->subterm());
        } else if (t->is_let()) {
            const auto* lt = t->as_let();
            for (Term* v : lt->values()) stk.push_back(v);
            stk.push_back(lt->subterm());
        } else if (t->is_application()) {
            const auto* app = t->as_app();
            FunctionSymbol* fn = app->function();
            if (!is_supported_symbol(fn)) return false;
            if (!is_supported_sort(fn->return_sort())) return false;
            for (Sort* ps : fn->param_sorts()) {
                if (!is_supported_sort(ps)) return false;
            }
            if (fn->is_defined() && fn->definition()) {
                stk.push_back(fn->definition());
            }
            for (Term* p : app->parameters()) stk.push_back(p);
        }
    }

    const bool is_int_nl_logic =
        (lname == "QF_NIA" || lname == "QF_UFNIA" || lname == "QF_ANIA" || lname == "QF_AUFNIA");
    if (mode == "auto" && (is_all_logic || is_int_nl_logic)) {
        if (saw_ff) return true;
        if (!saw_arith) return false;

        // Second pass: lexically scoped linearity check that tracks constant arguments per
        // (define-fun, const_param_mask) and per let-scope so identically named formal
        // parameters across distinct define-funs (e.g. `add(x, y)` vs `mul(x, y)`) never collide.
        struct FnMaskKey {
            const FunctionSymbol* fn;
            uint64_t mask;
            bool operator==(const FnMaskKey& o) const noexcept { return fn == o.fn && mask == o.mask; }
        };
        struct FnMaskHash {
            size_t operator()(const FnMaskKey& k) const noexcept {
                uint64_t h = reinterpret_cast<uintptr_t>(k.fn) * 0x9e3779b97f4a7c15ULL;
                return static_cast<size_t>(h ^ (k.mask + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2)));
            }
        };

        struct ScopeWork {
            const Term* root;
            std::unordered_set<const TermVariable*> const_vars;
        };
        std::vector<ScopeWork> fn_queue;
        std::unordered_set<FnMaskKey, FnMaskHash> seen_fn_masks;

        bool saw_nonlinear = false;
        size_t budget = 200000;

        auto scan_scope = [&](const Term* root, std::unordered_set<const TermVariable*> env_const) {
            struct Frame {
                const Term* term = nullptr;
                bool is_restore = false;
                std::vector<std::pair<const TermVariable*, bool>> saved_vars;
            };
            std::vector<Frame> work;
            work.push_back(Frame{root, false, {}});
            // Deduplicate visited terms at the base environment of this scope (no active let overrides).
            std::unordered_set<const Term*> vis_base;
            uint32_t let_depth = 0;

            while (!work.empty() && !saw_nonlinear) {
                if (budget == 0) { saw_nonlinear = true; break; }
                --budget;

                Frame fr = std::move(work.back());
                work.pop_back();
                if (fr.is_restore) {
                    --let_depth;
                    for (const auto& [tv, had] : fr.saved_vars) {
                        if (had) env_const.insert(tv);
                        else env_const.erase(tv);
                    }
                    continue;
                }
                const Term* t = fr.term;
                if (!t) continue;
                if (let_depth == 0 && !vis_base.insert(t).second) continue;

                if (t->is_annotated()) {
                    work.push_back(Frame{t->as_annot()->subterm(), false, {}});
                } else if (t->is_let()) {
                    const auto* lt = t->as_let();
                    auto vars = lt->variables();
                    auto vals = lt->values();
                    std::vector<uint8_t> val_is_const(vars.size(), 0);
                    for (size_t i = 0; i < vars.size(); ++i) {
                        val_is_const[i] = is_numeric_const_term(vals[i], &env_const) ? 1 : 0;
                    }
                    // Push restore frame, then subterm (runs under updated env), then values (run under outer env).
                    // Wait: LIFO stack -> push subterm + restore FIRST, then values LAST so values evaluate
                    // BEFORE env_const is mutated? Better: evaluate values before mutating via an EnterLet frame.
                    Frame restore;
                    restore.is_restore = true;
                    restore.saved_vars.reserve(vars.size());
                    for (size_t i = 0; i < vars.size(); ++i) {
                        restore.saved_vars.emplace_back(vars[i], env_const.count(vars[i]) > 0);
                    }
                    // Queue value expressions in outer env via fn_queue if let_depth == 0, else inline check:
                    // Actually push restore, then subterm, and scan vals right now in outer env using fn_queue?
                    // Even simpler: scan vals in outer env via recursive lambda ONLY for let values? No, push to
                    // fn_queue with a copy of env_const so we remain 100% iterative and stack-safe!
                    for (size_t i = 0; i < vals.size(); ++i) {
                        if (!val_is_const[i]) {
                            fn_queue.push_back(ScopeWork{vals[i], env_const});
                        }
                    }
                    for (size_t i = 0; i < vars.size(); ++i) {
                        if (val_is_const[i]) env_const.insert(vars[i]);
                        else env_const.erase(vars[i]);
                    }
                    ++let_depth;
                    work.push_back(std::move(restore));
                    work.push_back(Frame{lt->subterm(), false, {}});
                } else if (t->is_application()) {
                    const auto* app = t->as_app();
                    FunctionSymbol* fn = app->function();
                    if (fn->is_defined() && fn->definition()) {
                        auto dvars = fn->definition_vars();
                        uint64_t mask = 0;
                        std::unordered_set<const TermVariable*> fn_env;
                        for (size_t i = 0; i < dvars.size() && i < app->num_params(); ++i) {
                            if (i < 64 && is_numeric_const_term(app->param(i), &env_const)) {
                                mask |= (1ULL << i);
                                fn_env.insert(dvars[i]);
                            }
                        }
                        if (seen_fn_masks.insert(FnMaskKey{fn, mask}).second) {
                            fn_queue.push_back(ScopeWork{fn->definition(), std::move(fn_env)});
                        }
                    } else {
                        std::string_view nm = fn->name();
                        if (nm == smtlib::MUL && app->num_params() >= 2) {
                            int non_const_args = 0;
                            for (Term* p : app->parameters()) {
                                if (!is_numeric_const_term(p, &env_const)) ++non_const_args;
                            }
                            if (non_const_args >= 2) { saw_nonlinear = true; break; }
                        } else if ((nm == smtlib::DIVIDE || nm == smtlib::DIV || nm == smtlib::MOD) &&
                                   app->num_params() >= 2) {
                            for (size_t i = 1; i < app->num_params(); ++i) {
                                if (!is_numeric_const_term(app->param(i), &env_const)) {
                                    saw_nonlinear = true;
                                    break;
                                }
                            }
                            if (saw_nonlinear) break;
                        }
                    }
                    for (Term* p : app->parameters()) {
                        work.push_back(Frame{p, false, {}});
                    }
                }
            }
        };

        for (Term* t : assertions) fn_queue.push_back(ScopeWork{t, {}});
        for (Term* t : assumptions) fn_queue.push_back(ScopeWork{t, {}});

        size_t qhead = 0;
        while (qhead < fn_queue.size() && !saw_nonlinear) {
            ScopeWork sw = std::move(fn_queue[qhead++]);
            scan_scope(sw.root, std::move(sw.const_vars));
        }
        return saw_nonlinear;
    }
    return true;
}

void HelixMcsatBridge::invalidate_model() {
    model_built_ = false;
    array_models_.clear();
    uf_models_.clear();
}

void HelixMcsatBridge::reset() {
    solver_.reset();
    helix_to_mcsat_var_.clear();
    helix_sort_to_mcsat_.clear();
    helix_func_to_mcsat_.clear();
    normalized_cache_.clear();
    to_int_vars_.clear();
    rdiv_vars_.clear();
    idiv_vars_.clear();
    const_imod_info_.clear();
    purified_arith_vars_.clear();
    purified_ff_vars_.clear();
    tracked_uf_apps_.clear();
    tracked_uf_app_set_.clear();
    tracked_arrays_by_sort_.clear();
    tracked_stores_by_sort_.clear();
    tracked_selects_by_sort_.clear();
    tracked_consts_by_sort_.clear();
    tracked_array_set_.clear();
    tracked_select_set_.clear();
    invalidate_model();
    rdiv_entries_.clear();
    idiv_entries_.clear();
    emitted_axioms_.clear();
    emitted_axioms_log_.clear();
    scopes_.clear();
    external_depth_ = 0;
    synced_assertions_ = 0;
    next_aux_id_ = 0;
    unsat_assumptions_.clear();
}

void HelixMcsatBridge::push() {
    // Track caller stack depth; actual McsatSolver scopes are synced lazily on solve().
    ++external_depth_;
}

void HelixMcsatBridge::pop_to(uint32_t target_level) {
    invalidate_model();
    external_depth_ = target_level;
    while (scopes_.size() > target_level) {
        const BridgeScope s = scopes_.back();
        scopes_.pop_back();
        solver_.pop(1);
        synced_assertions_ = s.synced_assertions;
        rdiv_entries_.resize(s.rdiv_size);
        idiv_entries_.resize(s.idiv_size);
        while (emitted_axioms_log_.size() > s.emitted_axioms_size) {
            emitted_axioms_.erase(emitted_axioms_log_.back());
            emitted_axioms_log_.pop_back();
        }
    }
    unsat_assumptions_.clear();
}

void HelixMcsatBridge::pop(uint32_t levels) {
    if (levels == 0) return;
    const uint32_t target = (levels >= external_depth_) ? 0u : (external_depth_ - levels);
    pop_to(target);
}

McsatSortId HelixMcsatBridge::get_or_create_mcsat_sort(Sort* s) {
    Sort* rs = s->real_sort();
    if (rs->is_bool_sort()) return kBoolSort;
    if (rs->is_int_sort()) return kIntSort;
    if (rs->is_real_sort()) return kRealSort;
    if (auto it = helix_sort_to_mcsat_.find(rs); it != helix_sort_to_mcsat_.end()) {
        return it->second;
    }
    McsatSortId sid = kNullSort;
    if (rs->is_finite_field_sort()) {
        sid = solver_.terms().mk_ff_sort(rs->ff_order());
    } else if (rs->is_array_sort()) {
        McsatSortId idx_sid = get_or_create_mcsat_sort(rs->args()[0]);
        McsatSortId elem_sid = get_or_create_mcsat_sort(rs->args()[1]);
        sid = solver_.terms().mk_array_sort(idx_sid, elem_sid);
    } else {
        sid = solver_.terms().mk_uninterp_sort(rs->to_string());
    }
    helix_sort_to_mcsat_.emplace(rs, sid);
    return sid;
}

FuncSymId HelixMcsatBridge::get_or_create_mcsat_func(FunctionSymbol* fn) {
    if (auto it = helix_func_to_mcsat_.find(fn); it != helix_func_to_mcsat_.end()) {
        return it->second;
    }
    std::vector<McsatSortId> arg_sorts;
    arg_sorts.reserve(fn->num_params());
    for (Sort* ps : fn->param_sorts()) {
        arg_sorts.push_back(get_or_create_mcsat_sort(ps));
    }
    McsatSortId ret_sort = get_or_create_mcsat_sort(fn->return_sort());
    FuncSymId fid = solver_.terms().mk_func_symbol(fn->name(), std::move(arg_sorts), ret_sort);
    helix_func_to_mcsat_.emplace(fn, fid);
    return fid;
}

TermId HelixMcsatBridge::get_or_create_bool_var(Term* helix_const) {
    auto it = helix_to_mcsat_var_.find(helix_const);
    if (it != helix_to_mcsat_var_.end()) return it->second;
    std::string nm = helix_const->is_application()
                         ? std::string(helix_const->as_app()->function()->name())
                         : helix_const->to_string();
    TermId v = solver_.terms().mk_bool_var(nm);
    helix_to_mcsat_var_.emplace(helix_const, v);
    return v;
}

TermId HelixMcsatBridge::get_or_create_arith_var(Term* helix_const, bool is_int) {
    auto it = helix_to_mcsat_var_.find(helix_const);
    if (it != helix_to_mcsat_var_.end()) return it->second;
    std::string nm = helix_const->is_application()
                         ? std::string(helix_const->as_app()->function()->name())
                         : helix_const->to_string();
    TermId v = solver_.terms().mk_arith_var(nm, is_int);
    helix_to_mcsat_var_.emplace(helix_const, v);
    return v;
}

TermId HelixMcsatBridge::get_or_create_ff_var(Term* helix_const, Sort* sort) {
    auto it = helix_to_mcsat_var_.find(helix_const);
    if (it != helix_to_mcsat_var_.end()) return it->second;
    std::string nm = helix_const->is_application()
                         ? std::string(helix_const->as_app()->function()->name())
                         : helix_const->to_string();
    McsatSortId sid = get_or_create_mcsat_sort(sort);
    TermId v = solver_.terms().mk_ff_var(nm, sid);
    helix_to_mcsat_var_.emplace(helix_const, v);
    return v;
}

TermId HelixMcsatBridge::get_or_create_uninterp_var(Term* helix_const, Sort* sort) {
    auto it = helix_to_mcsat_var_.find(helix_const);
    if (it != helix_to_mcsat_var_.end()) return it->second;
    std::string nm = helix_const->is_application()
                         ? std::string(helix_const->as_app()->function()->name())
                         : helix_const->to_string();
    McsatSortId sid = get_or_create_mcsat_sort(sort);
    TermId v = solver_.terms().mk_uninterp_var(nm, sid);
    helix_to_mcsat_var_.emplace(helix_const, v);
    if (sort->real_sort()->is_array_sort()) {
        track_array_term(v, sort->real_sort());
    }
    return v;
}

TermId HelixMcsatBridge::purify_arith_arg(const RationalPoly& rp, bool is_int_sort,
                                          std::vector<TermId>& side_axioms) {
    auto& terms = solver_.terms();
    if (rp.is_constant()) {
        return terms.mk_arith_const(rp.const_value(), is_int_sort);
    }
    if (rp.den.is_one() && rp.num.terms.size() == 1 &&
        rp.num.terms[0].coeff.is_one() &&
        rp.num.terms[0].vars.size() == 1 &&
        rp.num.terms[0].vars[0].second == 1) {
        const TermId v = rp.num.terms[0].vars[0].first;
        if (!is_int_sort || terms.is_int(v)) {
            return v;
        }
    }
    PurifyArithKey key{rp, is_int_sort};
    TermId av = kNullTerm;
    if (auto it = purified_arith_vars_.find(key); it != purified_arith_vars_.end()) {
        av = it->second;
    } else {
        av = terms.mk_arith_var("@arg_" + std::to_string(next_aux_id_++), is_int_sort);
        purified_arith_vars_.emplace(std::move(key), av);
    }
    if (emitted_axioms_.insert(av).second) {
        emitted_axioms_log_.push_back(av);
        side_axioms.push_back(terms.mk_rpoly_eq(RationalPoly::from_var(av), rp));
    }
    return av;
}

TermId HelixMcsatBridge::purify_ff_arg(const CanonicalPoly& fp, Sort* ff_sort,
                                       std::vector<TermId>& side_axioms) {
    auto& terms = solver_.terms();
    const McsatSortId sid = get_or_create_mcsat_sort(ff_sort);
    const BigInt& p = terms.sort_info(sid).ff_order;
    if (fp.is_constant()) {
        return terms.mk_ff_const(fp.const_value(), sid);
    }
    if (fp.terms.size() == 1 && fp.terms[0].coeff.is_one() &&
        fp.terms[0].vars.size() == 1 && fp.terms[0].vars[0].second == 1) {
        return fp.terms[0].vars[0].first;
    }
    PurifyFfKey key{sid, fp};
    TermId av = kNullTerm;
    if (auto it = purified_ff_vars_.find(key); it != purified_ff_vars_.end()) {
        av = it->second;
    } else {
        av = terms.mk_ff_var("@ffarg_" + std::to_string(next_aux_id_++), sid);
        purified_ff_vars_.emplace(std::move(key), av);
    }
    if (emitted_axioms_.insert(av).second) {
        emitted_axioms_log_.push_back(av);
        side_axioms.push_back(
            terms.mk_ff_poly_eq0(ff_poly_sub(CanonicalPoly::from_var(av), fp, p), sid));
    }
    return av;
}

void HelixMcsatBridge::track_array_term(TermId mt, Sort* arr_sort) {
    mt = unsigned_term(mt);
    Sort* rs = arr_sort->real_sort();
    if (tracked_array_set_.insert(mt).second) {
        tracked_arrays_by_sort_[rs].push_back(mt);
        const TermKind k = solver_.terms().kind(mt);
        if (k == TermKind::STORE) {
            tracked_stores_by_sort_[rs].push_back(mt);
        } else if (k == TermKind::CONST_ARRAY) {
            tracked_consts_by_sort_[rs].push_back(mt);
        }
    }
}

RationalPoly HelixMcsatBridge::translate_to_int(const RationalPoly& arg,
                                                std::vector<TermId>& side_axioms) {
    if (arg.is_constant()) {
        return RationalPoly::from_bigint(arg.const_value().floor().numerator());
    }
    // If denominator is 1 and all variables in arg are Int, to_int(arg) == arg.
    if (arg.den.is_one()) {
        bool all_int = true;
        for (const auto& m : arg.num.terms) {
            for (const auto& [v, _] : m.vars) {
                if (!solver_.terms().is_int(v)) { all_int = false; break; }
            }
            if (!all_int) break;
        }
        if (all_int) return arg;
    }

    TermId f_var = kNullTerm;
    auto it = to_int_vars_.find(arg);
    if (it != to_int_vars_.end()) {
        f_var = it->second;
    } else {
        f_var = solver_.terms().mk_arith_var("@to_int_" + std::to_string(next_aux_id_++), true);
        to_int_vars_.emplace(arg, f_var);
    }

    if (emitted_axioms_.insert(f_var).second) {
        emitted_axioms_log_.push_back(f_var);
        RationalPoly fp = RationalPoly::from_var(f_var);
        RationalPoly fp1 = RationalPoly::add(fp, RationalPoly::from_bigint(BigInt(1)));
        // f <= arg < f + 1
        side_axioms.push_back(solver_.terms().mk_rpoly_le(fp, arg));
        side_axioms.push_back(solver_.terms().mk_rpoly_lt(arg, fp1));
    }
    return RationalPoly::from_var(f_var);
}

RationalPoly HelixMcsatBridge::translate_rdiv(const RationalPoly& a,
                                              const RationalPoly& b,
                                              std::vector<TermId>& side_axioms) {
    if (b.is_constant()) {
        Rational c = b.const_value();
        if (!c.is_zero()) {
            return RationalPoly::div_const(a, c);
        }
    }

    PairRPolyKey key{a, b};
    TermId q_var = kNullTerm;
    auto it = rdiv_vars_.find(key);
    if (it != rdiv_vars_.end()) {
        q_var = it->second;
    } else {
        q_var = solver_.terms().mk_arith_var("@rdiv_" + std::to_string(next_aux_id_++), false);
        rdiv_vars_.emplace(key, q_var);
    }

    if (emitted_axioms_.insert(q_var).second) {
        emitted_axioms_log_.push_back(q_var);
        auto& terms = solver_.terms();
        const RationalPoly zp = RationalPoly::zero();
        const RationalPoly qp = RationalPoly::from_var(q_var);
        const TermId b_eq_0 = terms.mk_rpoly_eq(b, zp);
        // (b != 0) => b * q = a
        const TermId def = terms.mk_rpoly_eq(RationalPoly::mul(b, qp), a);
        side_axioms.push_back(terms.mk_or(b_eq_0, def));

        // Functional congruence: (a = a2 /\ b = b2) => q = q2 (valid for both b = 0 and b != 0).
        for (const auto& prev : rdiv_entries_) {
            const TermId a_eq_a2 = terms.mk_rpoly_eq(a, prev.a);
            const TermId b_eq_b2 = terms.mk_rpoly_eq(b, prev.b);
            if (a_eq_a2 == kFalseTerm || b_eq_b2 == kFalseTerm) continue;
            const TermId q_eq_q2 = terms.mk_rpoly_eq(qp, RationalPoly::from_var(prev.q_var));
            side_axioms.push_back(
                terms.mk_or({negate_term(a_eq_a2), negate_term(b_eq_b2), q_eq_q2}));
        }
        rdiv_entries_.push_back(RDivEntry{a, b, q_var});
    }

    return RationalPoly::from_var(q_var);
}

std::pair<RationalPoly, RationalPoly> HelixMcsatBridge::translate_idivmod(
    const RationalPoly& a, const RationalPoly& b, std::vector<TermId>& side_axioms,
    bool need_div, bool need_mod) {
    if (a.is_constant() && b.is_constant()) {
        Rational av = a.const_value();
        Rational bv = b.const_value();
        if (av.is_integral() && bv.is_integral() && !bv.is_zero()) {
            BigInt q = BigInt::smt_div(av.numerator(), bv.numerator());
            BigInt r = BigInt::smt_mod(av.numerator(), bv.numerator());
            return {RationalPoly::from_bigint(q), RationalPoly::from_bigint(r)};
        }
    }

    // Symbolic variable-divisor remainder reduction for single-monomial non-constant b:
    // If a = b * q_shift + a_red as an exact Z-polynomial identity, then
    //   mod(a, b) == mod(a_red, b) holds UNCONDITIONALLY for all b in Z (including b = 0!).
    if (!need_div && need_mod && !b.is_constant() && a.den.is_one() && b.den.is_one() &&
        b.num.terms.size() == 1 && !a.num.terms.empty()) {
        const Monomial& bm = b.num.terms[0];
        if (!bm.coeff.is_zero()) {
            CanonicalPoly a_red_num;
            bool reduced = false;
            for (const auto& m : a.num.terms) {
                bool div_ok = (m.coeff % bm.coeff).is_zero();
                if (div_ok) {
                    size_t bi = 0;
                    for (size_t mi = 0; mi < m.vars.size() && bi < bm.vars.size(); ++mi) {
                        if (m.vars[mi].first == bm.vars[bi].first) {
                            if (m.vars[mi].second < bm.vars[bi].second) { div_ok = false; break; }
                            ++bi;
                        } else if (m.vars[mi].first > bm.vars[bi].first) {
                            div_ok = false;
                            break;
                        }
                    }
                    if (bi < bm.vars.size()) div_ok = false;
                }
                if (div_ok) {
                    reduced = true;
                } else {
                    a_red_num.terms.push_back(m);
                }
            }
            if (reduced) {
                a_red_num.canonicalize();
                RationalPoly a_red{std::move(a_red_num), BigInt(1)};
                auto [q_sub, r_sub] = translate_idivmod(a_red, b, side_axioms, false, true);
                (void)q_sub;
                return {RationalPoly::zero(), std::move(r_sub)};
            }
        }
    }

    // Euclidean div/mod normalization for constant nonzero divisors:
    //   1. Negative constant b = -M: div(a, -M) = -div(a, M), mod(a, -M) = mod(a, M).
    //   2. Nested constant-modulus congruence collapse: if monomial c * rest * r_k has
    //      r_k = mod(orig_a, K) = orig_a - K * q_k with M | (c * K), substitute r_k -> orig_a
    //      and shift quotient by -(c * K / M) * q_k * rest.
    //   3. Coefficient reduction mod M: a = M * q_shift + a_red.
    //   4. Small-modulus univariate constant-residue detection (2 <= M <= 64).
    std::vector<int64_t> small_mod_residues;
    if (b.is_constant() && !b.const_value().is_zero() && b.const_value().is_integral()) {
        BigInt bv = b.const_value().numerator();
        if (bv.is_negative()) {
            auto [q_pos, r_pos] = translate_idivmod(
                a, RationalPoly::from_bigint(bv.abs()), side_axioms, need_div, need_mod);
            return {RationalPoly::neg(q_pos), std::move(r_pos)};
        }
        if (bv.is_one()) {
            return {a, RationalPoly::zero()};
        }
        if (a.den.is_one()) {
            // 2. Nested constant-modulus congruence collapse (e.g., mod(2*x1*mod(x3, 2^31), 2^32)).
            if (!const_imod_info_.empty() && a.num.terms.size() <= 64) {
                bool collapsed = false;
                RationalPoly a_new = RationalPoly::zero();
                RationalPoly q_extra = RationalPoly::zero();
                for (const auto& m : a.num.terms) {
                    bool replaced = false;
                    for (size_t vi = 0; vi < m.vars.size(); ++vi) {
                        if (m.vars[vi].second != 1) continue;
                        auto mit = const_imod_info_.find(m.vars[vi].first);
                        if (mit == const_imod_info_.end()) continue;
                        const ConstModInfo& info = mit->second;
                        if (emitted_axioms_.count(info.q_var) == 0) continue;
                        if (info.orig_a.num.terms.size() > 8) continue;
                        BigInt prod_ck = m.coeff * info.modulus;
                        if (!(prod_ck % bv).is_zero()) continue;

                        BigInt factor = prod_ck / bv;
                        CanonicalPoly rest_cp;
                        Monomial rest_m;
                        rest_m.coeff = BigInt(1);
                        rest_m.vars.reserve(m.vars.size() - 1);
                        for (size_t k = 0; k < m.vars.size(); ++k) {
                            if (k != vi) rest_m.vars.push_back(m.vars[k]);
                        }
                        rest_cp.terms.push_back(std::move(rest_m));
                        RationalPoly rest_rp{std::move(rest_cp), BigInt(1)};

                        // m = c * orig_a * rest - M * (factor * q_k * rest)
                        RationalPoly term_repl = RationalPoly::mul(
                            RationalPoly::mul(RationalPoly::from_bigint(m.coeff), info.orig_a),
                            rest_rp);
                        a_new = RationalPoly::add(a_new, term_repl);
                        if (need_div) {
                            RationalPoly q_term = RationalPoly::mul(
                                RationalPoly::mul(RationalPoly::from_bigint(-factor),
                                                  RationalPoly::from_var(info.q_var)),
                                rest_rp);
                            q_extra = RationalPoly::add(q_extra, q_term);
                        }
                        replaced = true;
                        collapsed = true;
                        break;
                    }
                    if (!replaced) {
                        CanonicalPoly single;
                        single.terms.push_back(m);
                        a_new = RationalPoly::add(a_new, RationalPoly{std::move(single), BigInt(1)});
                    }
                }
                if (collapsed) {
                    auto [q_sub, r_sub] =
                        translate_idivmod(a_new, b, side_axioms, need_div, need_mod);
                    return {need_div ? RationalPoly::add(q_extra, q_sub) : RationalPoly::zero(),
                            std::move(r_sub)};
                }
            }

            // 3. Reduce coefficients mod M.
            CanonicalPoly q_shift_num;
            CanonicalPoly a_red_num;
            bool shifted = false;
            for (const auto& m : a.num.terms) {
                BigInt q_c = BigInt::smt_div(m.coeff, bv);
                BigInt r_c = BigInt::smt_mod(m.coeff, bv);
                if (!q_c.is_zero()) {
                    shifted = true;
                    q_shift_num.terms.push_back(Monomial{std::move(q_c), m.vars});
                }
                if (!r_c.is_zero()) {
                    a_red_num.terms.push_back(Monomial{std::move(r_c), m.vars});
                }
            }
            if (shifted) {
                q_shift_num.canonicalize();
                a_red_num.canonicalize();
                RationalPoly q_shift{std::move(q_shift_num), BigInt(1)};
                if (a_red_num.is_zero()) {
                    return {std::move(q_shift), RationalPoly::zero()};
                }
                RationalPoly a_red{std::move(a_red_num), BigInt(1)};
                auto [q_sub, r_sub] = translate_idivmod(a_red, b, side_axioms, need_div, need_mod);
                return {need_div ? RationalPoly::add(q_shift, q_sub) : RationalPoly::zero(),
                        std::move(r_sub)};
            }

            // 4. Small-modulus univariate polynomial residue analysis (2 <= M <= 64).
            if (bv.fits_i64()) {
                const int64_t m_i64 = bv.to_i64();
                if (m_i64 >= 2 && m_i64 <= 64) {
                    TermId uni_var = kNullTerm;
                    bool is_univariate_int = true;
                    for (const auto& mon : a.num.terms) {
                        if (mon.vars.size() > 1) { is_univariate_int = false; break; }
                        if (mon.vars.size() == 1) {
                            TermId v = mon.vars[0].first;
                            if (!solver_.terms().is_int(v)) { is_univariate_int = false; break; }
                            if (uni_var == kNullTerm) uni_var = v;
                            else if (uni_var != v) { is_univariate_int = false; break; }
                        }
                    }
                    if (is_univariate_int && uni_var != kNullTerm) {
                        std::vector<std::pair<int64_t, uint32_t>> mods;
                        mods.reserve(a.num.terms.size());
                        for (const auto& mon : a.num.terms) {
                            int64_t cm = BigInt::smt_mod(mon.coeff, bv).to_i64();
                            uint32_t deg = mon.vars.empty() ? 0u : mon.vars[0].second;
                            mods.emplace_back(cm, deg);
                        }
                        auto mod_pow = [m_i64](int64_t base, uint32_t exp) -> int64_t {
                            int64_t res = 1;
                            base %= m_i64;
                            while (exp > 0) {
                                if (exp & 1u) res = (res * base) % m_i64;
                                base = (base * base) % m_i64;
                                exp >>= 1;
                            }
                            return res;
                        };
                        small_mod_residues.reserve(static_cast<size_t>(m_i64));
                        for (int64_t r = 0; r < m_i64; ++r) {
                            int64_t val = 0;
                            for (const auto& [cm, deg] : mods) {
                                val = (val + cm * mod_pow(r, deg)) % m_i64;
                            }
                            if (val < 0) val += m_i64;
                            small_mod_residues.push_back(val);
                        }
                        std::sort(small_mod_residues.begin(), small_mod_residues.end());
                        small_mod_residues.erase(
                            std::unique(small_mod_residues.begin(), small_mod_residues.end()),
                            small_mod_residues.end());
                        if (small_mod_residues.size() == 1 && !need_div) {
                            return {RationalPoly::zero(),
                                    RationalPoly::from_bigint(BigInt(small_mod_residues[0]))};
                        }
                    }
                }
            }
        }
    }

    PairRPolyKey key{a, b};
    TermId q_var = kNullTerm;
    TermId r_var = kNullTerm;
    auto it = idiv_vars_.find(key);
    if (it != idiv_vars_.end()) {
        q_var = it->second.first;
        r_var = it->second.second;
    } else {
        uint32_t id = next_aux_id_++;
        q_var = solver_.terms().mk_arith_var("@idiv_" + std::to_string(id), true);
        r_var = solver_.terms().mk_arith_var("@imod_" + std::to_string(id), true);
        idiv_vars_.emplace(key, std::make_pair(q_var, r_var));
    }

    auto& terms = solver_.terms();
    const RationalPoly zp = RationalPoly::zero();
    const RationalPoly qp = RationalPoly::from_var(q_var);
    const RationalPoly rp = RationalPoly::from_var(r_var);
    const RationalPoly one = RationalPoly::from_bigint(BigInt(1));
    const bool b_nonzero_const = b.is_constant() && !b.const_value().is_zero();

    if (emitted_axioms_.insert(q_var).second) {
        emitted_axioms_log_.push_back(q_var);

        if (need_mod) {
            // Emit linked (q, r) definition: a = b*q + r /\ 0 <= r < |b|
            if (emitted_axioms_.insert(r_var).second) {
                emitted_axioms_log_.push_back(r_var);
            }
            if (b_nonzero_const) {
                BigInt abs_b = b.const_value().numerator().abs();
                if (a.den.is_one() && b.const_value().is_integral() && !b.const_value().is_negative()) {
                    const_imod_info_.emplace(r_var, ConstModInfo{a, abs_b, q_var});
                }
                side_axioms.push_back(terms.mk_rpoly_eq(a, RationalPoly::add(RationalPoly::mul(b, qp), rp)));
                if (!small_mod_residues.empty() &&
                    small_mod_residues.size() < static_cast<size_t>(abs_b.to_i64())) {
                    side_axioms.push_back(
                        terms.mk_rpoly_ge(rp, RationalPoly::from_bigint(BigInt(small_mod_residues.front()))));
                    side_axioms.push_back(
                        terms.mk_rpoly_le(rp, RationalPoly::from_bigint(BigInt(small_mod_residues.back()))));
                    if (small_mod_residues.size() <= 4) {
                        std::vector<TermId> disj;
                        disj.reserve(small_mod_residues.size());
                        for (int64_t rv : small_mod_residues) {
                            disj.push_back(terms.mk_rpoly_eq(rp, RationalPoly::from_bigint(BigInt(rv))));
                        }
                        side_axioms.push_back(disj.size() == 1 ? disj[0] : terms.mk_or(std::move(disj)));
                    }
                } else {
                    side_axioms.push_back(terms.mk_rpoly_ge(rp, zp));
                    side_axioms.push_back(terms.mk_rpoly_le(rp, RationalPoly::from_bigint(abs_b - BigInt(1))));
                }
            } else {
                const TermId b_eq_0 = terms.mk_rpoly_eq(b, zp);
                const TermId b_gt_0 = terms.mk_rpoly_gt(b, zp);
                const TermId b_lt_0 = terms.mk_rpoly_lt(b, zp);
                side_axioms.push_back(terms.mk_or(
                    b_eq_0, terms.mk_rpoly_eq(a, RationalPoly::add(RationalPoly::mul(b, qp), rp))));
                side_axioms.push_back(terms.mk_or(b_eq_0, terms.mk_rpoly_ge(rp, zp)));
                side_axioms.push_back(terms.mk_implies(b_gt_0, terms.mk_rpoly_le(rp, RationalPoly::sub(b, one))));
                side_axioms.push_back(
                    terms.mk_implies(b_lt_0, terms.mk_rpoly_le(rp, RationalPoly::sub(RationalPoly::neg(b), one))));
            }
        } else {
            // div-only fast encoding: eliminate redundant r_var via rem = a - b*q directly!
            const RationalPoly rem = RationalPoly::sub(a, RationalPoly::mul(b, qp));
            if (b_nonzero_const) {
                BigInt abs_b = b.const_value().numerator().abs();
                side_axioms.push_back(terms.mk_rpoly_ge(rem, zp));
                side_axioms.push_back(terms.mk_rpoly_le(rem, RationalPoly::from_bigint(abs_b - BigInt(1))));
            } else {
                const TermId b_eq_0 = terms.mk_rpoly_eq(b, zp);
                const TermId b_gt_0 = terms.mk_rpoly_gt(b, zp);
                const TermId b_lt_0 = terms.mk_rpoly_lt(b, zp);
                side_axioms.push_back(terms.mk_or(b_eq_0, terms.mk_rpoly_ge(rem, zp)));
                side_axioms.push_back(terms.mk_implies(b_gt_0, terms.mk_rpoly_le(rem, RationalPoly::sub(b, one))));
                side_axioms.push_back(
                    terms.mk_implies(b_lt_0, terms.mk_rpoly_le(rem, RationalPoly::sub(RationalPoly::neg(b), one))));
            }
        }

        // Functional congruence: (a = a2 /\ b = b2) => (q = q2 [/\ r = r2]).
        for (const auto& prev : idiv_entries_) {
            const bool prev_nonzero_const = prev.b.is_constant() && !prev.b.const_value().is_zero();
            if (b_nonzero_const && prev_nonzero_const) {
                if (!(b == prev.b)) continue;
                if (idiv_entries_.size() > 64) continue;
            }
            const TermId a_eq_a2 = terms.mk_rpoly_eq(a, prev.a);
            const TermId b_eq_b2 = terms.mk_rpoly_eq(b, prev.b);
            if (a_eq_a2 == kFalseTerm || b_eq_b2 == kFalseTerm) continue;
            const TermId q_eq_q2 = terms.mk_rpoly_eq(qp, RationalPoly::from_var(prev.q_var));
            side_axioms.push_back(terms.mk_or({negate_term(a_eq_a2), negate_term(b_eq_b2), q_eq_q2}));
            if (need_mod && emitted_axioms_.count(prev.r_var) > 0) {
                const TermId r_eq_r2 = terms.mk_rpoly_eq(rp, RationalPoly::from_var(prev.r_var));
                side_axioms.push_back(terms.mk_or({negate_term(a_eq_a2), negate_term(b_eq_b2), r_eq_r2}));
            }
        }
        idiv_entries_.push_back(IDivEntry{a, b, q_var, r_var});
    } else if (need_mod && emitted_axioms_.insert(r_var).second) {
        // q_var was previously emitted in div-only mode; now bind r_var = a - b*q when b != 0.
        emitted_axioms_log_.push_back(r_var);
        if (b_nonzero_const) {
            BigInt abs_b = b.const_value().numerator().abs();
            if (a.den.is_one() && b.const_value().is_integral() && !b.const_value().is_negative()) {
                const_imod_info_.emplace(r_var, ConstModInfo{a, abs_b, q_var});
            }
            side_axioms.push_back(terms.mk_rpoly_eq(a, RationalPoly::add(RationalPoly::mul(b, qp), rp)));
        } else {
            const TermId b_eq_0 = terms.mk_rpoly_eq(b, zp);
            side_axioms.push_back(terms.mk_or(
                b_eq_0, terms.mk_rpoly_eq(a, RationalPoly::add(RationalPoly::mul(b, qp), rp))));
        }
        for (const auto& prev : idiv_entries_) {
            if (prev.r_var == r_var || emitted_axioms_.count(prev.r_var) == 0) continue;
            const bool prev_nonzero_const = prev.b.is_constant() && !prev.b.const_value().is_zero();
            if (b_nonzero_const && prev_nonzero_const) {
                if (!(b == prev.b)) continue;
                if (idiv_entries_.size() > 64) continue;
            }
            const TermId a_eq_a2 = terms.mk_rpoly_eq(a, prev.a);
            const TermId b_eq_b2 = terms.mk_rpoly_eq(b, prev.b);
            if (a_eq_a2 == kFalseTerm || b_eq_b2 == kFalseTerm) continue;
            const TermId r_eq_r2 = terms.mk_rpoly_eq(rp, RationalPoly::from_var(prev.r_var));
            side_axioms.push_back(terms.mk_or({negate_term(a_eq_a2), negate_term(b_eq_b2), r_eq_r2}));
        }
    }

    return {need_div ? RationalPoly::from_var(q_var) : RationalPoly::zero(),
            need_mod ? RationalPoly::from_var(r_var) : RationalPoly::zero()};
}

namespace {

Term* strip_annots_fast(Term* t) noexcept {
    while (t && t->is_annotated()) t = t->as_annot()->subterm();
    return t;
}

bool extract_int_const_nonzero(Term* t, BigInt& out) noexcept {
    t = strip_annots_fast(t);
    if (!t) return false;
    if (t->is_constant() && t->sort()->real_sort()->is_int_sort() &&
        t->as_const()->rational().is_integral()) {
        out = t->as_const()->rational().numerator();
        return !out.is_zero();
    }
    if (t->is_application() && t->as_app()->function()->name() == smtlib::MINUS &&
        t->as_app()->num_params() == 1) {
        if (extract_int_const_nonzero(t->as_app()->param(0), out)) {
            out = -out;
            return true;
        }
    }
    return false;
}

bool match_const_div_node(Term* t, Term*& out_a, BigInt& out_m) noexcept {
    t = strip_annots_fast(t);
    if (!t || !t->is_application()) return false;
    const auto* app = t->as_app();
    if (app->function()->name() != smtlib::DIV || app->num_params() != 2) return false;
    if (!t->sort()->real_sort()->is_int_sort()) return false;
    BigInt m;
    if (!extract_int_const_nonzero(app->param(1), m)) return false;
    out_a = strip_annots_fast(app->param(0));
    out_m = std::move(m);
    return out_a && out_a->sort()->real_sort()->is_int_sort();
}

// Extracts `sign * div(A, M) + sum(pos) - sum(neg)` from a top-level Int sum/diff/div node.
bool decompose_linear_const_div(Term* expr, int& sign_out, Term*& a_out, BigInt& m_out,
                                std::vector<Term*>& pos_out, std::vector<Term*>& neg_out) {
    expr = strip_annots_fast(expr);
    if (!expr || !expr->sort()->real_sort()->is_int_sort()) return false;
    if (match_const_div_node(expr, a_out, m_out)) {
        sign_out = 1;
        return true;
    }
    if (!expr->is_application()) return false;
    const auto* app = expr->as_app();
    const std::string_view nm = app->function()->name();
    auto ps = app->parameters();
    if (nm == smtlib::MINUS && ps.size() == 1) {
        if (match_const_div_node(ps[0], a_out, m_out)) {
            sign_out = -1;
            return true;
        }
        return false;
    }
    if (nm == smtlib::PLUS) {
        size_t found = ps.size();
        for (size_t i = 0; i < ps.size(); ++i) {
            Term* cand_a = nullptr;
            BigInt cand_m;
            if (match_const_div_node(ps[i], cand_a, cand_m)) {
                if (found != ps.size()) return false; // multiple divs
                found = i;
                a_out = cand_a;
                m_out = std::move(cand_m);
                sign_out = 1;
            }
        }
        if (found == ps.size()) return false;
        for (size_t i = 0; i < ps.size(); ++i) {
            if (i != found) pos_out.push_back(strip_annots_fast(ps[i]));
        }
        return true;
    }
    if (nm == smtlib::MINUS && ps.size() >= 2) {
        size_t found = ps.size();
        for (size_t i = 0; i < ps.size(); ++i) {
            Term* cand_a = nullptr;
            BigInt cand_m;
            if (match_const_div_node(ps[i], cand_a, cand_m)) {
                if (found != ps.size()) return false;
                found = i;
                a_out = cand_a;
                m_out = std::move(cand_m);
                sign_out = (i == 0) ? 1 : -1;
            }
        }
        if (found == ps.size()) return false;
        for (size_t i = 0; i < ps.size(); ++i) {
            if (i == found) continue;
            if (i == 0) pos_out.push_back(strip_annots_fast(ps[i]));
            else neg_out.push_back(strip_annots_fast(ps[i]));
        }
        return true;
    }
    return false;
}

} // namespace

Term* HelixMcsatBridge::normalize_helix_term(Term* t) {
    if (!t) return nullptr;
    t = strip_annots_fast(t);
    auto it = normalized_cache_.find(t);
    if (it != normalized_cache_.end()) return it->second;
    Term* res = formula_unlet(t);
    if (th_.has_defined_funs()) {
        Term* expanded = expand_definitions(th_, res);
        if (expanded && expanded != res) {
            res = formula_unlet(expanded);
        }
    }
    res = strip_annots_fast(res);
    normalized_cache_.emplace(t, res);
    if (res != t) normalized_cache_.emplace(res, res);
    return res;
}

void HelixMcsatBridge::translate_dag(Term* root, TranslateCache& cache,
                                     std::vector<TermId>& side_axioms) {
    root = strip_annots_fast(root);
    if (!root) return;

    auto is_cached = [&](Term* t) -> bool {
        Sort* rs = t->sort()->real_sort();
        if (rs->is_bool_sort()) return cache.bool_memo.find(t) != cache.bool_memo.end();
        if (rs->is_int_sort() || rs->is_real_sort()) return cache.arith_memo.find(t) != cache.arith_memo.end();
        if (rs->is_finite_field_sort()) return cache.ff_memo.find(t) != cache.ff_memo.end();
        return cache.term_memo.find(t) != cache.term_memo.end();
    };
    if (is_cached(root)) return;

    struct Frame {
        Term* t;
        bool expanded;
    };
    std::vector<Frame> stk;
    stk.push_back(Frame{root, false});

    auto& terms = solver_.terms();

    while (!stk.empty()) {
        Frame f = stk.back();
        stk.pop_back();
        Term* t = f.t;

        if (is_cached(t)) continue;

        Sort* rs = t->sort()->real_sort();
        const bool is_bool_sort = rs->is_bool_sort();
        const bool is_int_sort = rs->is_int_sort();
        const bool is_arith_sort = is_int_sort || rs->is_real_sort();
        const bool is_ff_sort = rs->is_finite_field_sort();

        if (!f.expanded) {
            if (t->is_constant()) {
                if (is_ff_sort) {
                    cache.ff_memo.emplace(t, ff_poly_from_const(t->as_const()->as_bigint(), rs->ff_order()));
                } else {
                    cache.arith_memo.emplace(t, RationalPoly::from_rational(t->as_const()->rational()));
                }
                continue;
            }
            assert(t->is_application());
            const auto* app = t->as_app();
            FunctionSymbol* fn = app->function();
            if (fn->is_uninterpreted() && app->num_params() == 0) {
                if (is_bool_sort) {
                    cache.bool_memo.emplace(t, get_or_create_bool_var(t));
                } else if (is_arith_sort) {
                    cache.arith_memo.emplace(t, RationalPoly::from_var(get_or_create_arith_var(t, is_int_sort)));
                } else if (is_ff_sort) {
                    cache.ff_memo.emplace(t, CanonicalPoly::from_var(get_or_create_ff_var(t, rs)));
                } else {
                    cache.term_memo.emplace(t, get_or_create_uninterp_var(t, rs));
                }
                continue;
            }
            const std::string_view nm = fn->name();
            if (!fn->is_uninterpreted()) {
                if (is_bool_sort && nm == "true") {
                    cache.bool_memo.emplace(t, kTrueTerm);
                    continue;
                }
                if (is_bool_sort && nm == "false") {
                    cache.bool_memo.emplace(t, kFalseTerm);
                    continue;
                }
                if (is_bool_sort && nm == smtlib::DISTINCT && app->num_params() > 2 &&
                    app->param(0)->sort()->real_sort()->is_bool_sort()) {
                    cache.bool_memo.emplace(t, kFalseTerm);
                    continue;
                }
                if (is_bool_sort && nm == smtlib::IS_INT &&
                    app->param(0)->sort()->real_sort()->is_int_sort()) {
                    cache.bool_memo.emplace(t, kTrueTerm);
                    continue;
                }
            }

            // Direct elimination of top-level constant-divisor `div(A, M)` in binary Int comparisons:
            //   E <= div(A, M)  <=>  M*E <= A
            //   E >  div(A, M)  <=>  M*E >  A
            //   E >= div(A, M)  <=>  M*E + M - 1 >= A
            //   E <  div(A, M)  <=>  M*E + M - 1 <  A
            //   E == div(A, M)  <=>  M*E <= A /\ A <= M*E + M - 1
            if (!fn->is_uninterpreted() && is_bool_sort && app->num_params() == 2 &&
                (nm == smtlib::LEQ || nm == smtlib::LT || nm == smtlib::GEQ ||
                 nm == smtlib::GT || nm == smtlib::EQUALS) &&
                app->param(0)->sort()->real_sort()->is_int_sort() &&
                app->param(1)->sort()->real_sort()->is_int_sort()) {
                Term* lhs = strip_annots_fast(app->param(0));
                Term* rhs = strip_annots_fast(app->param(1));
                int sgn = 0;
                Term* div_a = nullptr;
                BigInt div_m;
                std::vector<Term*> d_pos, d_neg;
                bool on_rhs = decompose_linear_const_div(rhs, sgn, div_a, div_m, d_pos, d_neg);
                bool on_lhs = false;
                if (!on_rhs) {
                    on_lhs = decompose_linear_const_div(lhs, sgn, div_a, div_m, d_pos, d_neg);
                }
                if (on_rhs || on_lhs) {
                    if (div_m.is_negative()) {
                        div_m = div_m.abs();
                        sgn = -sgn;
                    }
                    // Normalize to: E <op> div(A, M) with M > 0.
                    // If on_rhs: lhs <rel> sgn*div + d_pos - d_neg
                    //   sgn == +1: (lhs - d_pos + d_neg) <rel> div
                    //   sgn == -1: (-lhs + d_pos - d_neg) <flip(rel)> div
                    // If on_lhs: sgn*div + d_pos - d_neg <rel> rhs
                    //   sgn == +1: (rhs - d_pos + d_neg) <flip(rel)> div
                    //   sgn == -1: (-rhs + d_pos - d_neg) <rel> div
                    ConstDivCmpRewrite rw;
                    rw.a_term = div_a;
                    rw.modulus = std::move(div_m);
                    bool flip_rel = false;
                    if (on_rhs) {
                        if (sgn > 0) {
                            rw.e_pos.push_back(lhs);
                            rw.e_pos.insert(rw.e_pos.end(), d_neg.begin(), d_neg.end());
                            rw.e_neg.insert(rw.e_neg.end(), d_pos.begin(), d_pos.end());
                            flip_rel = false;
                        } else {
                            rw.e_neg.push_back(lhs);
                            rw.e_pos.insert(rw.e_pos.end(), d_pos.begin(), d_pos.end());
                            rw.e_neg.insert(rw.e_neg.end(), d_neg.begin(), d_neg.end());
                            flip_rel = true;
                        }
                    } else {
                        if (sgn > 0) {
                            rw.e_pos.push_back(rhs);
                            rw.e_pos.insert(rw.e_pos.end(), d_neg.begin(), d_neg.end());
                            rw.e_neg.insert(rw.e_neg.end(), d_pos.begin(), d_pos.end());
                            flip_rel = true;
                        } else {
                            rw.e_neg.push_back(rhs);
                            rw.e_pos.insert(rw.e_pos.end(), d_pos.begin(), d_pos.end());
                            rw.e_neg.insert(rw.e_neg.end(), d_neg.begin(), d_neg.end());
                            flip_rel = false;
                        }
                    }
                    if (nm == smtlib::EQUALS) rw.cmp_kind = 4;
                    else if (nm == smtlib::LEQ) rw.cmp_kind = flip_rel ? 2 : 0;
                    else if (nm == smtlib::LT)  rw.cmp_kind = flip_rel ? 3 : 1;
                    else if (nm == smtlib::GEQ) rw.cmp_kind = flip_rel ? 0 : 2;
                    else                        rw.cmp_kind = flip_rel ? 1 : 3;

                    stk.push_back(Frame{t, true});
                    if (!is_cached(rw.a_term)) stk.push_back(Frame{rw.a_term, false});
                    for (Term* p : rw.e_pos) {
                        if (!is_cached(p)) stk.push_back(Frame{p, false});
                    }
                    for (Term* p : rw.e_neg) {
                        if (!is_cached(p)) stk.push_back(Frame{p, false});
                    }
                    cache.div_rewrites.emplace(t, std::move(rw));
                    continue;
                }
            }

            stk.push_back(Frame{t, true});
            auto ps = app->parameters();
            for (size_t i = ps.size(); i-- > 0;) {
                Term* child = strip_annots_fast(ps[i]);
                if (!is_cached(child)) {
                    stk.push_back(Frame{child, false});
                }
            }
            continue;
        }

        // Post-order: all children are in cache.
        const auto* app = t->as_app();
        FunctionSymbol* fn = app->function();
        const std::string_view nm = fn->name();
        auto ps = app->parameters();

        auto get_b = [&](Term* c) -> TermId {
            return cache.bool_memo.at(strip_annots_fast(c));
        };
        auto get_a = [&](Term* c) -> const RationalPoly& {
            return cache.arith_memo.at(strip_annots_fast(c));
        };
        auto get_ff = [&](Term* c) -> const CanonicalPoly& {
            return cache.ff_memo.at(strip_annots_fast(c));
        };
        auto get_t = [&](Term* c) -> TermId {
            return cache.term_memo.at(strip_annots_fast(c));
        };
        auto get_arg_term = [&](Term* c) -> TermId {
            c = strip_annots_fast(c);
            Sort* cs = c->sort()->real_sort();
            if (cs->is_bool_sort()) return cache.bool_memo.at(c);
            if (cs->is_int_sort() || cs->is_real_sort()) {
                return purify_arith_arg(cache.arith_memo.at(c), cs->is_int_sort(), side_axioms);
            }
            if (cs->is_finite_field_sort()) {
                return purify_ff_arg(cache.ff_memo.at(c), cs, side_axioms);
            }
            return cache.term_memo.at(c);
        };
        auto store_term_result = [&](TermId mt) {
            if (is_bool_sort) {
                cache.bool_memo.emplace(t, mt);
            } else if (is_arith_sort) {
                cache.arith_memo.emplace(t, RationalPoly::from_var(mt));
            } else if (is_ff_sort) {
                cache.ff_memo.emplace(t, CanonicalPoly::from_var(mt));
            } else {
                cache.term_memo.emplace(t, mt);
                if (rs->is_array_sort()) track_array_term(mt, rs);
            }
        };

        // Uninterpreted function application f(a_1, ..., a_k)
        if (fn->is_uninterpreted()) {
            std::vector<TermId> args;
            args.reserve(ps.size());
            for (Term* p : ps) args.push_back(get_arg_term(p));
            TermId mt = terms.mk_uf_app(get_or_create_mcsat_func(fn), std::move(args));
            if (tracked_uf_app_set_.insert(mt).second) {
                tracked_uf_apps_[fn].push_back(mt);
            }
            store_term_result(mt);
            continue;
        }

        // Array operations (SELECT / STORE / CONST_ARRAY)
        if (nm == smtlib::SELECT) {
            TermId arr_t = get_arg_term(ps[0]);
            TermId idx_t = get_arg_term(ps[1]);
            TermId mt = terms.mk_select(arr_t, idx_t);
            Sort* base_arr_sort = ps[0]->sort()->real_sort();
            track_array_term(arr_t, base_arr_sort);
            if (tracked_select_set_.insert(mt).second) {
                tracked_selects_by_sort_[base_arr_sort].push_back(mt);
            }
            store_term_result(mt);
            continue;
        }
        if (nm == smtlib::STORE) {
            TermId arr_t = get_arg_term(ps[0]);
            TermId idx_t = get_arg_term(ps[1]);
            TermId val_t = get_arg_term(ps[2]);
            TermId mt = terms.mk_store(arr_t, idx_t, val_t);
            track_array_term(arr_t, rs);
            track_array_term(mt, rs);
            cache.term_memo.emplace(t, mt);
            continue;
        }
        if (nm == smtlib::CONST_SYM && rs->is_array_sort()) {
            TermId dv_t = get_arg_term(ps[0]);
            TermId mt = terms.mk_const_array(get_or_create_mcsat_sort(rs), dv_t);
            track_array_term(mt, rs);
            cache.term_memo.emplace(t, mt);
            continue;
        }

        if (is_bool_sort) {
            auto dr_it = cache.div_rewrites.find(t);
            if (dr_it != cache.div_rewrites.end()) {
                const ConstDivCmpRewrite& rw = dr_it->second;
                const RationalPoly& A = get_a(rw.a_term);
                RationalPoly E = RationalPoly::zero();
                for (Term* p : rw.e_pos) E = RationalPoly::add(E, get_a(p));
                for (Term* p : rw.e_neg) E = RationalPoly::sub(E, get_a(p));
                const RationalPoly Mp = RationalPoly::from_bigint(rw.modulus);
                const RationalPoly ME = RationalPoly::mul(Mp, E);
                const RationalPoly ME_hi = RationalPoly::add(
                    ME, RationalPoly::from_bigint(rw.modulus - BigInt(1)));
                TermId res = kTrueTerm;
                switch (rw.cmp_kind) {
                    case 0: res = terms.mk_rpoly_le(ME, A); break;        // E <= div(A, M)
                    case 1: res = terms.mk_rpoly_lt(ME_hi, A); break;     // E <  div(A, M)
                    case 2: res = terms.mk_rpoly_ge(ME_hi, A); break;     // E >= div(A, M)
                    case 3: res = terms.mk_rpoly_gt(ME, A); break;        // E >  div(A, M)
                    default: {                                            // E == div(A, M)
                        TermId lo = terms.mk_rpoly_le(ME, A);
                        TermId hi = terms.mk_rpoly_le(A, ME_hi);
                        res = terms.mk_and({lo, hi});
                        break;
                    }
                }
                cache.bool_memo.emplace(t, res);
                continue;
            }

            TermId res = kTrueTerm;
            if (nm == smtlib::NOT) {
                res = negate_term(get_b(ps[0]));
            } else if (nm == smtlib::AND) {
                std::vector<TermId> args;
                args.reserve(ps.size());
                for (Term* p : ps) args.push_back(get_b(p));
                res = terms.mk_and(std::move(args));
            } else if (nm == smtlib::OR) {
                std::vector<TermId> args;
                args.reserve(ps.size());
                for (Term* p : ps) args.push_back(get_b(p));
                res = terms.mk_or(std::move(args));
            } else if (nm == smtlib::XOR) {
                std::vector<TermId> args;
                args.reserve(ps.size());
                for (Term* p : ps) args.push_back(get_b(p));
                res = terms.mk_xor(std::move(args));
            } else if (nm == smtlib::IMPLIES) {
                TermId acc = get_b(ps.back());
                for (size_t i = ps.size() - 1; i > 0; --i) {
                    acc = terms.mk_implies(get_b(ps[i - 1]), acc);
                }
                res = acc;
            } else if (nm == smtlib::ITE) {
                res = terms.mk_bool_ite(get_b(ps[0]), get_b(ps[1]), get_b(ps[2]));
            } else if (nm == smtlib::EQUALS) {
                std::vector<TermId> conj;
                Sort* ps0_rs = ps[0]->sort()->real_sort();
                if (ps0_rs->is_bool_sort()) {
                    for (size_t i = 0; i + 1 < ps.size(); ++i) {
                        conj.push_back(terms.mk_bool_eq(get_b(ps[i]), get_b(ps[i + 1])));
                    }
                } else if (ps0_rs->is_int_sort() || ps0_rs->is_real_sort()) {
                    for (size_t i = 0; i + 1 < ps.size(); ++i) {
                        conj.push_back(terms.mk_rpoly_eq(get_a(ps[i]), get_a(ps[i + 1])));
                    }
                } else if (ps0_rs->is_finite_field_sort()) {
                    const McsatSortId sid = get_or_create_mcsat_sort(ps0_rs);
                    const BigInt& mod_p = terms.sort_info(sid).ff_order;
                    for (size_t i = 0; i + 1 < ps.size(); ++i) {
                        conj.push_back(terms.mk_ff_poly_eq0(
                            ff_poly_sub(get_ff(ps[i]), get_ff(ps[i + 1]), mod_p), sid));
                    }
                } else {
                    for (size_t i = 0; i + 1 < ps.size(); ++i) {
                        conj.push_back(terms.mk_term_eq(get_t(ps[i]), get_t(ps[i + 1])));
                    }
                }
                res = conj.size() == 1 ? conj[0] : terms.mk_and(std::move(conj));
            } else if (nm == smtlib::DISTINCT) {
                if (ps.size() <= 1) {
                    res = kTrueTerm;
                } else if (ps[0]->sort()->real_sort()->is_bool_sort()) {
                    res = (ps.size() > 2) ? kFalseTerm
                                          : negate_term(terms.mk_bool_eq(get_b(ps[0]), get_b(ps[1])));
                } else if (ps[0]->sort()->real_sort()->is_int_sort() ||
                           ps[0]->sort()->real_sort()->is_real_sort()) {
                    std::vector<TermId> conj;
                    for (size_t i = 0; i < ps.size(); ++i) {
                        for (size_t j = i + 1; j < ps.size(); ++j) {
                            conj.push_back(negate_term(terms.mk_rpoly_eq(get_a(ps[i]), get_a(ps[j]))));
                        }
                    }
                    res = conj.size() == 1 ? conj[0] : terms.mk_and(std::move(conj));
                } else if (ps[0]->sort()->real_sort()->is_finite_field_sort()) {
                    Sort* ps0_rs = ps[0]->sort()->real_sort();
                    const McsatSortId sid = get_or_create_mcsat_sort(ps0_rs);
                    const BigInt& mod_p = terms.sort_info(sid).ff_order;
                    std::vector<TermId> conj;
                    for (size_t i = 0; i < ps.size(); ++i) {
                        for (size_t j = i + 1; j < ps.size(); ++j) {
                            conj.push_back(negate_term(terms.mk_ff_poly_eq0(
                                ff_poly_sub(get_ff(ps[i]), get_ff(ps[j]), mod_p), sid)));
                        }
                    }
                    res = conj.size() == 1 ? conj[0] : terms.mk_and(std::move(conj));
                } else {
                    std::vector<TermId> conj;
                    for (size_t i = 0; i < ps.size(); ++i) {
                        for (size_t j = i + 1; j < ps.size(); ++j) {
                            conj.push_back(negate_term(terms.mk_term_eq(get_t(ps[i]), get_t(ps[j]))));
                        }
                    }
                    res = conj.size() == 1 ? conj[0] : terms.mk_and(std::move(conj));
                }
            } else if (nm == smtlib::LT || nm == smtlib::LEQ || nm == smtlib::GT || nm == smtlib::GEQ) {
                std::vector<TermId> conj;
                for (size_t i = 0; i + 1 < ps.size(); ++i) {
                    const RationalPoly& lhs = get_a(ps[i]);
                    const RationalPoly& rhs = get_a(ps[i + 1]);
                    if (nm == smtlib::LT) conj.push_back(terms.mk_rpoly_lt(lhs, rhs));
                    else if (nm == smtlib::LEQ) conj.push_back(terms.mk_rpoly_le(lhs, rhs));
                    else if (nm == smtlib::GT) conj.push_back(terms.mk_rpoly_gt(lhs, rhs));
                    else conj.push_back(terms.mk_rpoly_ge(lhs, rhs));
                }
                res = conj.size() == 1 ? conj[0] : terms.mk_and(std::move(conj));
            } else if (nm == smtlib::IS_INT) {
                const RationalPoly& a = get_a(ps[0]);
                if (a.is_constant()) {
                    res = a.const_value().is_integral() ? kTrueTerm : kFalseTerm;
                } else {
                    RationalPoly fv = translate_to_int(a, side_axioms);
                    res = terms.mk_rpoly_eq(a, fv);
                }
            } else if (nm == smtlib::DIVISIBLE) {
                BigInt n(fn->indices()[0]);
                const RationalPoly& a = get_a(ps[0]);
                if (n.is_zero()) {
                    res = terms.mk_rpoly_eq(a, RationalPoly::zero());
                } else if (n.is_one()) {
                    res = kTrueTerm;
                } else if (a.is_constant() && a.const_value().is_integral()) {
                    res = (a.const_value().numerator() % n).is_zero() ? kTrueTerm : kFalseTerm;
                } else {
                    auto [q, r] = translate_idivmod(a, RationalPoly::from_bigint(n), side_axioms, false, true);
                    (void)q;
                    res = terms.mk_rpoly_eq(r, RationalPoly::zero());
                }
            } else {
                assert(false && "Unsupported boolean term in HelixMcsatBridge");
            }
            cache.bool_memo.emplace(t, res);
        } else if (is_arith_sort) {
            RationalPoly res = RationalPoly::zero();
            if (nm == smtlib::PLUS) {
                res = get_a(ps[0]);
                for (size_t i = 1; i < ps.size(); ++i) {
                    res = RationalPoly::add(res, get_a(ps[i]));
                }
            } else if (nm == smtlib::MINUS) {
                if (ps.size() == 1) {
                    res = RationalPoly::neg(get_a(ps[0]));
                } else {
                    res = get_a(ps[0]);
                    for (size_t i = 1; i < ps.size(); ++i) {
                        res = RationalPoly::sub(res, get_a(ps[i]));
                    }
                }
            } else if (nm == smtlib::MUL) {
                res = get_a(ps[0]);
                for (size_t i = 1; i < ps.size(); ++i) {
                    res = RationalPoly::mul(res, get_a(ps[i]));
                }
            } else if (nm == smtlib::DIVIDE) {
                res = get_a(ps[0]);
                for (size_t i = 1; i < ps.size(); ++i) {
                    res = translate_rdiv(res, get_a(ps[i]), side_axioms);
                }
            } else if (nm == smtlib::DIV) {
                res = get_a(ps[0]);
                for (size_t i = 1; i < ps.size(); ++i) {
                    auto [q, r] = translate_idivmod(res, get_a(ps[i]), side_axioms, true, false);
                    (void)r;
                    res = std::move(q);
                }
            } else if (nm == smtlib::MOD) {
                auto [q, r] = translate_idivmod(get_a(ps[0]), get_a(ps[1]), side_axioms, false, true);
                (void)q;
                res = std::move(r);
            } else if (nm == smtlib::ABS) {
                const RationalPoly& a = get_a(ps[0]);
                if (a.is_constant()) {
                    res = RationalPoly::from_rational(a.const_value().abs());
                } else {
                    TermId c = terms.mk_rpoly_ge(a, RationalPoly::zero());
                    res = terms.mk_arith_ite(c, a, RationalPoly::neg(a), is_int_sort);
                }
            } else if (nm == smtlib::TO_REAL) {
                res = get_a(ps[0]);
            } else if (nm == smtlib::TO_INT) {
                res = translate_to_int(get_a(ps[0]), side_axioms);
            } else if (nm == smtlib::ITE) {
                res = terms.mk_arith_ite(get_b(ps[0]), get_a(ps[1]), get_a(ps[2]), is_int_sort);
            } else {
                assert(false && "Unsupported arithmetic term in HelixMcsatBridge");
            }
            cache.arith_memo.emplace(t, std::move(res));
        } else if (is_ff_sort) {
            const BigInt& mod_p = rs->ff_order();
            CanonicalPoly res;
            if (nm == smtlib::FF_ADD) {
                res = get_ff(ps[0]);
                for (size_t i = 1; i < ps.size(); ++i) {
                    res = ff_poly_add(res, get_ff(ps[i]), mod_p);
                }
            } else if (nm == smtlib::FF_SUB) {
                res = get_ff(ps[0]);
                for (size_t i = 1; i < ps.size(); ++i) {
                    res = ff_poly_sub(res, get_ff(ps[i]), mod_p);
                }
            } else if (nm == smtlib::FF_NEG) {
                res = ff_poly_neg(get_ff(ps[0]), mod_p);
            } else if (nm == smtlib::FF_MUL) {
                res = get_ff(ps[0]);
                for (size_t i = 1; i < ps.size(); ++i) {
                    res = ff_poly_mul(res, get_ff(ps[i]), mod_p);
                }
            } else if (nm == smtlib::FF_BITSUM) {
                res = CanonicalPoly::zero();
                BigInt weight = BigInt::one();
                const BigInt two(2);
                for (size_t i = 0; i < ps.size(); ++i) {
                    if (!weight.is_zero()) {
                        res = ff_poly_add(res, ff_poly_scale(get_ff(ps[i]), weight, mod_p), mod_p);
                    }
                    weight = ff_mul(weight, two, mod_p);
                }
            } else if (nm == smtlib::ITE) {
                const TermId c = get_b(ps[0]);
                if (c == kTrueTerm) {
                    res = get_ff(ps[1]);
                } else if (c == kFalseTerm) {
                    res = get_ff(ps[2]);
                } else if (get_ff(ps[1]) == get_ff(ps[2])) {
                    res = get_ff(ps[1]);
                } else {
                    const TermId tb = purify_ff_arg(get_ff(ps[1]), rs, side_axioms);
                    const TermId eb = purify_ff_arg(get_ff(ps[2]), rs, side_axioms);
                    res = CanonicalPoly::from_var(terms.mk_term_ite(c, tb, eb));
                }
            } else {
                assert(false && "Unsupported finite-field term in HelixMcsatBridge");
            }
            cache.ff_memo.emplace(t, std::move(res));
        } else {
            // UNINTERP / ARRAY term-level operators (ITE; UF_APP/STORE/SELECT/CONST handled above).
            assert(nm == smtlib::ITE);
            TermId mt = terms.mk_term_ite(get_b(ps[0]), get_t(ps[1]), get_t(ps[2]));
            cache.term_memo.emplace(t, mt);
            if (rs->is_array_sort()) track_array_term(mt, rs);
        }
    }
}

TermId HelixMcsatBridge::translate_bool_root(Term* t, TranslateCache& cache,
                                             std::vector<TermId>& side_axioms) {
    Term* norm = normalize_helix_term(t);
    translate_dag(norm, cache, side_axioms);
    return cache.bool_memo.at(norm);
}

bool HelixMcsatBridge::sync_assertions(std::span<Term* const> assertions,
                                       std::span<const size_t> assertion_marks) {
    // If synced state somehow drifted past current assertion stack (e.g. reset_assertions), reset.
    if (scopes_.size() > assertion_marks.size() || synced_assertions_ > assertions.size()) {
        reset();
    } else {
        for (size_t i = 0; i < scopes_.size(); ++i) {
            if (scopes_[i].synced_assertions != assertion_marks[i]) {
                reset();
                break;
            }
        }
    }

    const size_t target_scopes = assertion_marks.size();
    external_depth_ = static_cast<uint32_t>(target_scopes);

    for (size_t lvl = scopes_.size(); lvl <= target_scopes; ++lvl) {
        const size_t end_idx = (lvl < target_scopes) ? assertion_marks[lvl] : assertions.size();
        if (synced_assertions_ < end_idx) {
            TranslateCache cache;
            std::vector<TermId> batch;
            std::vector<TermId> side_axioms;
            batch.reserve(end_idx - synced_assertions_);
            for (size_t i = synced_assertions_; i < end_idx; ++i) {
                batch.push_back(translate_bool_root(assertions[i], cache, side_axioms));
            }
            for (TermId ax : side_axioms) batch.push_back(ax);
            solver_.assert_formulas(batch);
            synced_assertions_ = end_idx;
        }
        if (lvl < target_scopes) {
            scopes_.push_back(BridgeScope{
                synced_assertions_,
                rdiv_entries_.size(),
                idiv_entries_.size(),
                emitted_axioms_log_.size(),
            });
            solver_.push();
        }
    }
    return true;
}

BridgeResult HelixMcsatBridge::solve(std::span<Term* const> assertions,
                                     std::span<const size_t> assertion_marks,
                                     std::span<Term* const> assumptions) {
    invalidate_model();
    unsat_assumptions_.clear();
    sync_assertions(assertions, assertion_marks);

    McsatStatus st = McsatStatus::UNKNOWN;
    if (assumptions.empty()) {
        st = solver_.solve();
    } else {
        // Translate assumptions; any side axioms generated for assumptions are globally valid
        // theory axioms (div/mod/rdiv/to_int) and can be safely asserted at current scope.
        TranslateCache cache;
        std::vector<TermId> side_axioms;
        std::vector<TermId> mcsat_assumps;
        mcsat_assumps.reserve(assumptions.size());
        for (Term* a : assumptions) {
            mcsat_assumps.push_back(translate_bool_root(a, cache, side_axioms));
        }
        if (!side_axioms.empty()) {
            solver_.assert_formulas(side_axioms);
        }
        st = solver_.solve_with_assumptions(mcsat_assumps);
        if (st == McsatStatus::UNSAT) {
            for (size_t idx : solver_.unsat_assumption_indices()) {
                if (idx < assumptions.size()) {
                    unsat_assumptions_.push_back(assumptions[idx]);
                }
            }
        }
    }

    switch (st) {
        case McsatStatus::SAT: return BridgeResult::SAT;
        case McsatStatus::UNSAT: return BridgeResult::UNSAT;
        default: return BridgeResult::UNKNOWN;
    }
}

// === Exact Model Evaluation (Iterative + Memoized, with Polynomial Sign Fast-Path) ===

HelixMcsatBridge::PolyEvalState::~PolyEvalState() {
    if (assign) lp_assignment_delete(assign);
    if (ctx) lp_polynomial_context_detach(ctx);
    if (order) lp_variable_order_detach(order);
    if (vdb) lp_variable_db_detach(vdb);
}

void HelixMcsatBridge::PolyEvalState::ensure_init() {
    if (ctx) return;
    vdb = lp_variable_db_new();
    order = lp_variable_order_new();
    ctx = lp_polynomial_context_new(lp_Z, vdb, order);
    assign = lp_assignment_new(vdb);
}

TermId HelixMcsatBridge::PolyEvalState::get_or_add_leaf(Term* key, const McsatValue& val) {
    ensure_init();
    auto it = term_to_leaf.find(key);
    if (it != term_to_leaf.end()) {
        return pos_term(it->second);
    }
    const uint32_t idx = static_cast<uint32_t>(leaf_to_lp.size());
    std::string nm = "v" + std::to_string(idx);
    lp_variable_t lv = lp_variable_db_new_variable(vdb, nm.c_str());
    lp_variable_order_push(order, lv);
    lp_assignment_set_value(assign, lv, &val.lp_value());
    leaf_to_lp.push_back(lv);
    term_to_leaf.emplace(key, idx);
    return pos_term(idx);
}

bool HelixMcsatBridge::ConcreteVal::operator==(const ConcreteVal& o) const noexcept {
    if (is_array != o.is_array) return false;
    if (is_array) {
        if (arr == o.arr) return true;
        if (!arr || !o.arr) return false;
        return arr->equals_extensional(*o.arr);
    }
    return scalar == o.scalar;
}

HelixMcsatBridge::ConcreteVal HelixMcsatBridge::ConcreteArray::read(const ConcreteVal& idx) const {
    for (const auto& [k, v] : overrides) {
        if (k == idx) return v;
    }
    return default_val;
}

void HelixMcsatBridge::ConcreteArray::write(const ConcreteVal& idx, const ConcreteVal& val) {
    for (size_t i = 0; i < overrides.size(); ++i) {
        if (overrides[i].first == idx) {
            if (val == default_val) {
                overrides[i] = std::move(overrides.back());
                overrides.pop_back();
            } else {
                overrides[i].second = val;
            }
            return;
        }
    }
    if (val != default_val) {
        overrides.emplace_back(idx, val);
    }
}

bool HelixMcsatBridge::ConcreteArray::equals_extensional(const ConcreteArray& o) const noexcept {
    Sort* idx_s = sort->real_sort()->args()[0]->real_sort();
    if (idx_s->is_bool_sort()) {
        ConcreteVal bt = ConcreteVal::from_scalar(McsatValue::from_bool(true));
        ConcreteVal bf = ConcreteVal::from_scalar(McsatValue::from_bool(false));
        return read(bt) == o.read(bt) && read(bf) == o.read(bf);
    }
    if (default_val == o.default_val) {
        if (overrides.size() != o.overrides.size()) return false;
        for (const auto& [k, v] : overrides) {
            if (o.read(k) != v) return false;
        }
        return true;
    }
    if (idx_s->is_finite_field_sort()) {
        const BigInt& ord = idx_s->ff_order();
        if (ord.fits_u64()) {
            const uint64_t card = ord.to_u64();
            if (card > 0 && card <= 256 && overrides.size() + o.overrides.size() >= card) {
                for (uint64_t i = 0; i < card; ++i) {
                    ConcreteVal k = ConcreteVal::from_scalar(McsatValue::from_int(static_cast<int64_t>(i)));
                    if (read(k) != o.read(k)) return false;
                }
                return true;
            }
        }
    }
    return false;
}

HelixMcsatBridge::ConcreteVal HelixMcsatBridge::default_concrete_val(Sort* sort) const {
    Sort* rs = sort->real_sort();
    if (rs->is_bool_sort()) return ConcreteVal::from_scalar(McsatValue::from_bool(false));
    if (rs->is_int_sort() || rs->is_real_sort() || rs->is_finite_field_sort()) {
        return ConcreteVal::from_scalar(McsatValue::from_int(0));
    }
    if (rs->is_array_sort()) {
        auto ca = std::make_shared<ConcreteArray>();
        ca->sort = rs;
        ca->default_val = default_concrete_val(rs->args()[1]);
        return ConcreteVal::from_array(std::move(ca));
    }
    return ConcreteVal::from_scalar(McsatValue::from_abstract(0));
}

HelixMcsatBridge::ConcreteVal HelixMcsatBridge::pick_different_val(
    Sort* sort, const std::vector<ConcreteVal>& avoid) const {
    auto is_avoided = [&](const ConcreteVal& cand) -> bool {
        for (const auto& a : avoid) {
            if (a == cand) return true;
        }
        return false;
    };
    Sort* rs = sort->real_sort();
    if (rs->is_bool_sort()) {
        ConcreteVal f = ConcreteVal::from_scalar(McsatValue::from_bool(false));
        if (!is_avoided(f)) return f;
        return ConcreteVal::from_scalar(McsatValue::from_bool(true));
    }
    if (rs->is_int_sort() || rs->is_real_sort()) {
        for (int64_t k = 0; k < 1000000; ++k) {
            ConcreteVal c1 = ConcreteVal::from_scalar(McsatValue::from_int(k));
            if (!is_avoided(c1)) return c1;
            if (k > 0) {
                ConcreteVal c2 = ConcreteVal::from_scalar(McsatValue::from_int(-k));
                if (!is_avoided(c2)) return c2;
            }
        }
        return ConcreteVal::from_scalar(McsatValue::from_int(0));
    }
    if (rs->is_finite_field_sort()) {
        const BigInt& p = rs->ff_order();
        for (BigInt k = BigInt::zero(); k < p && k < BigInt(1000000); k += BigInt::one()) {
            ConcreteVal c = ConcreteVal::from_scalar(McsatValue::from_bigint(k));
            if (!is_avoided(c)) return c;
        }
        return ConcreteVal::from_scalar(McsatValue::from_int(0));
    }
    if (rs->is_array_sort()) {
        Sort* idx_s = rs->args()[0]->real_sort();
        Sort* elem_s = rs->args()[1]->real_sort();
        // First try constant arrays with distinct element values.
        std::vector<ConcreteVal> tried_elems;
        for (int attempt = 0; attempt < 64; ++attempt) {
            ConcreteVal ev = pick_different_val(elem_s, tried_elems);
            tried_elems.push_back(ev);
            auto ca = std::make_shared<ConcreteArray>();
            ca->sort = rs;
            ca->default_val = ev;
            ConcreteVal cand = ConcreteVal::from_array(std::move(ca));
            if (!is_avoided(cand)) return cand;
        }
        // Fallback: constant array + one fresh index override.
        ConcreteVal base_e = default_concrete_val(elem_s);
        ConcreteVal alt_e = pick_different_val(elem_s, {base_e});
        std::vector<ConcreteVal> tried_idxs;
        for (int attempt = 0; attempt < 128; ++attempt) {
            ConcreteVal iv = pick_different_val(idx_s, tried_idxs);
            tried_idxs.push_back(iv);
            auto ca = std::make_shared<ConcreteArray>();
            ca->sort = rs;
            ca->default_val = base_e;
            ca->write(iv, alt_e);
            ConcreteVal cand = ConcreteVal::from_array(std::move(ca));
            if (!is_avoided(cand)) return cand;
        }
        return default_concrete_val(rs);
    }
    // Uninterpreted sort: pick smallest non-avoided abstract ID.
    for (int64_t id = 0; id < 1000000; ++id) {
        ConcreteVal c = ConcreteVal::from_scalar(McsatValue::from_abstract(id));
        if (!is_avoided(c)) return c;
    }
    return ConcreteVal::from_scalar(McsatValue::from_abstract(0));
}

bool HelixMcsatBridge::get_mcsat_scalar_value(TermId tid, McsatValue& out) const {
    if (tid == kTrueTerm) {
        out = McsatValue::from_bool(true);
        return true;
    }
    if (tid == kFalseTerm) {
        out = McsatValue::from_bool(false);
        return true;
    }
    const TermId pos = unsigned_term(tid);
    const auto& terms = solver_.terms();
    if (terms.kind(pos) == TermKind::ARITH_CONST) {
        out = McsatValue::from_rational(terms.node(pos).const_val);
        return true;
    }
    if (terms.kind(pos) == TermKind::FF_CONST) {
        out = McsatValue::from_bigint(terms.node(pos).const_val.numerator());
        return true;
    }
    if (!solver_.get_value(pos, out)) return false;
    if (terms.is_bool(pos) && is_neg_term(tid)) {
        out = McsatValue::from_bool(!out.bool_value());
    }
    return true;
}

bool HelixMcsatBridge::get_mcsat_concrete_value(TermId tid, Sort* sort, ConcreteVal& out) const {
    Sort* rs = sort->real_sort();
    McsatValue mv;
    if (!get_mcsat_scalar_value(tid, mv)) return false;
    if (rs->is_array_sort()) {
        if (!mv.is_abstract()) return false;
        auto sit = array_models_.find(rs);
        if (sit == array_models_.end()) return false;
        auto ait = sit->second.find(mv.abstract_value());
        if (ait == sit->second.end()) return false;
        out = ConcreteVal::from_array(ait->second);
        return true;
    }
    out = ConcreteVal::from_scalar(std::move(mv));
    return true;
}

void HelixMcsatBridge::ensure_uf_array_model() {
    if (model_built_) return;
    model_built_ = true;
    array_models_.clear();
    uf_models_.clear();

    if (tracked_arrays_by_sort_.empty() && tracked_uf_apps_.empty()) {
        return;
    }

    const auto& terms = solver_.terms();

    // 1. Build extensional concrete array models bottom-up by nesting depth.
    std::vector<Sort*> arr_sorts;
    arr_sorts.reserve(tracked_arrays_by_sort_.size());
    for (const auto& [s, _] : tracked_arrays_by_sort_) arr_sorts.push_back(s);
    std::sort(arr_sorts.begin(), arr_sorts.end(), [](Sort* a, Sort* b) {
        const uint32_t da = array_sort_depth(a);
        const uint32_t db = array_sort_depth(b);
        if (da != db) return da < db;
        return a->id() < b->id();
    });

    for (Sort* arr_sort : arr_sorts) {
        Sort* idx_sort = arr_sort->args()[0]->real_sort();
        Sort* elem_sort = arr_sort->args()[1]->real_sort();

        // Collect all active array abstract IDs for this sort.
        std::unordered_map<int64_t, uint32_t> id_to_vid;
        std::vector<int64_t> vid_to_id;
        auto get_or_add_vid = [&](int64_t aid) -> uint32_t {
            auto it = id_to_vid.find(aid);
            if (it != id_to_vid.end()) return it->second;
            const uint32_t v = static_cast<uint32_t>(vid_to_id.size());
            id_to_vid.emplace(aid, v);
            vid_to_id.push_back(aid);
            return v;
        };

        for (TermId at : tracked_arrays_by_sort_[arr_sort]) {
            McsatValue mv;
            if (get_mcsat_scalar_value(at, mv) && mv.is_abstract()) {
                get_or_add_vid(mv.abstract_value());
            }
        }
        const uint32_t V = static_cast<uint32_t>(vid_to_id.size());
        if (V == 0) continue;

        struct ActiveStore {
            uint32_t store_vid;
            uint32_t base_vid;
            ConcreteVal idx_val;
            ConcreteVal elem_val;
        };
        struct ActiveSelect {
            uint32_t arr_vid;
            ConcreteVal idx_val;
            ConcreteVal elem_val;
        };
        struct ActiveConst {
            uint32_t arr_vid;
            ConcreteVal def_val;
        };

        std::vector<ActiveStore> stores;
        std::vector<ActiveSelect> selects;
        std::vector<ActiveConst> consts;

        if (auto sit = tracked_stores_by_sort_.find(arr_sort); sit != tracked_stores_by_sort_.end()) {
            for (TermId st : sit->second) {
                const auto& ch = terms.node(st).children;
                McsatValue smv, bmv;
                ConcreteVal iv, ev;
                if (get_mcsat_scalar_value(st, smv) && smv.is_abstract() &&
                    get_mcsat_scalar_value(ch[0], bmv) && bmv.is_abstract() &&
                    get_mcsat_concrete_value(ch[1], idx_sort, iv) &&
                    get_mcsat_concrete_value(ch[2], elem_sort, ev)) {
                    stores.push_back(ActiveStore{
                        get_or_add_vid(smv.abstract_value()),
                        get_or_add_vid(bmv.abstract_value()),
                        std::move(iv), std::move(ev)});
                }
            }
        }
        if (auto sit = tracked_selects_by_sort_.find(arr_sort); sit != tracked_selects_by_sort_.end()) {
            for (TermId sel : sit->second) {
                const auto& ch = terms.node(sel).children;
                McsatValue amv;
                ConcreteVal iv, ev;
                if (get_mcsat_scalar_value(ch[0], amv) && amv.is_abstract() &&
                    get_mcsat_concrete_value(ch[1], idx_sort, iv) &&
                    get_mcsat_concrete_value(sel, elem_sort, ev)) {
                    selects.push_back(ActiveSelect{
                        get_or_add_vid(amv.abstract_value()),
                        std::move(iv), std::move(ev)});
                }
            }
        }
        if (auto cit = tracked_consts_by_sort_.find(arr_sort); cit != tracked_consts_by_sort_.end()) {
            for (TermId ca : cit->second) {
                const auto& ch = terms.node(ca).children;
                McsatValue amv;
                ConcreteVal dv;
                if (get_mcsat_scalar_value(ca, amv) && amv.is_abstract() &&
                    get_mcsat_concrete_value(ch[0], elem_sort, dv)) {
                    consts.push_back(ActiveConst{
                        get_or_add_vid(amv.abstract_value()), std::move(dv)});
                }
            }
        }

        const uint32_t NV = static_cast<uint32_t>(vid_to_id.size());
        struct Edge { uint32_t to; size_t store_idx; };
        std::vector<std::vector<Edge>> adj(NV);
        for (size_t i = 0; i < stores.size(); ++i) {
            if (stores[i].store_vid == stores[i].base_vid) continue;
            adj[stores[i].store_vid].push_back(Edge{stores[i].base_vid, i});
            adj[stores[i].base_vid].push_back(Edge{stores[i].store_vid, i});
        }

        // Primary weak-equivalence connected components.
        std::vector<uint32_t> prim_comp(NV, UINT32_MAX);
        uint32_t num_prim = 0;
        std::vector<uint32_t> q;
        q.reserve(NV);
        for (uint32_t s = 0; s < NV; ++s) {
            if (prim_comp[s] != UINT32_MAX) continue;
            const uint32_t cid = num_prim++;
            prim_comp[s] = cid;
            q.clear();
            q.push_back(s);
            for (size_t head = 0; head < q.size(); ++head) {
                for (const Edge& e : adj[q[head]]) {
                    if (prim_comp[e.to] == UINT32_MAX) {
                        prim_comp[e.to] = cid;
                        q.push_back(e.to);
                    }
                }
            }
        }

        std::vector<ConcreteVal> comp_default(num_prim, default_concrete_val(elem_sort));
        std::vector<bool> comp_has_const(num_prim, false);
        for (const auto& ac : consts) {
            const uint32_t cid = prim_comp[ac.arr_vid];
            if (!comp_has_const[cid]) {
                comp_default[cid] = ac.def_val;
                comp_has_const[cid] = true;
            }
        }

        std::vector<std::shared_ptr<ConcreteArray>> built(NV);
        for (uint32_t v = 0; v < NV; ++v) {
            built[v] = std::make_shared<ConcreteArray>();
            built[v]->sort = arr_sort;
            built[v]->default_val = comp_default[prim_comp[v]];
        }

        // Collect all distinct used concrete index values.
        std::vector<ConcreteVal> used_indices;
        auto add_used_idx = [&](const ConcreteVal& iv) {
            for (const auto& u : used_indices) {
                if (u == iv) return;
            }
            used_indices.push_back(iv);
        };
        if (idx_sort->is_bool_sort()) {
            add_used_idx(ConcreteVal::from_scalar(McsatValue::from_bool(false)));
            add_used_idx(ConcreteVal::from_scalar(McsatValue::from_bool(true)));
        }
        for (const auto& st : stores) add_used_idx(st.idx_val);
        for (const auto& sel : selects) add_used_idx(sel.idx_val);

        // Assign consistent element values at each used index `k_val` per k-weak component.
        std::vector<uint32_t> bool_comp_k[2];
        std::vector<bool> bool_k_hard[2];
        for (const ConcreteVal& k_val : used_indices) {
            std::vector<uint32_t> comp_k(NV, UINT32_MAX);
            uint32_t num_k = 0;
            for (uint32_t s = 0; s < NV; ++s) {
                if (comp_k[s] != UINT32_MAX) continue;
                const uint32_t cid = num_k++;
                comp_k[s] = cid;
                q.clear();
                q.push_back(s);
                for (size_t head = 0; head < q.size(); ++head) {
                    for (const Edge& e : adj[q[head]]) {
                        if (stores[e.store_idx].idx_val == k_val) continue;
                        if (comp_k[e.to] == UINT32_MAX) {
                            comp_k[e.to] = cid;
                            q.push_back(e.to);
                        }
                    }
                }
            }

            std::vector<bool> k_fixed(num_k, false);
            std::vector<ConcreteVal> k_elem(num_k);
            std::vector<uint32_t> k_prim(num_k, 0);
            for (uint32_t v = 0; v < NV; ++v) k_prim[comp_k[v]] = prim_comp[v];

            for (const auto& sel : selects) {
                if (sel.idx_val == k_val) {
                    const uint32_t wk = comp_k[sel.arr_vid];
                    if (!k_fixed[wk]) { k_fixed[wk] = true; k_elem[wk] = sel.elem_val; }
                }
            }
            for (const auto& st : stores) {
                if (st.idx_val == k_val) {
                    const uint32_t wk = comp_k[st.store_vid];
                    if (!k_fixed[wk]) { k_fixed[wk] = true; k_elem[wk] = st.elem_val; }
                }
            }
            for (const auto& ac : consts) {
                const uint32_t wk = comp_k[ac.arr_vid];
                if (!k_fixed[wk]) { k_fixed[wk] = true; k_elem[wk] = ac.def_val; }
            }

            if (idx_sort->is_bool_sort() && !k_val.is_array && k_val.scalar.is_bool()) {
                const int bi = k_val.scalar.bool_value() ? 1 : 0;
                bool_comp_k[bi] = comp_k;
                bool_k_hard[bi] = k_fixed;
            }

            // For unconstrained k-weak components inside a primary component that was split
            // by a store at `k_val`, choose distinct values so extensionality holds.
            std::vector<std::vector<uint32_t>> prim_to_kcomps(num_prim);
            for (uint32_t wk = 0; wk < num_k; ++wk) prim_to_kcomps[k_prim[wk]].push_back(wk);

            for (uint32_t pc = 0; pc < num_prim; ++pc) {
                const auto& wks = prim_to_kcomps[pc];
                if (wks.size() <= 1) continue;
                std::vector<ConcreteVal> taken;
                for (uint32_t wk : wks) {
                    if (k_fixed[wk]) taken.push_back(k_elem[wk]);
                }
                for (uint32_t wk : wks) {
                    if (!k_fixed[wk]) {
                        ConcreteVal nv = pick_different_val(elem_sort, taken);
                        taken.push_back(nv);
                        k_fixed[wk] = true;
                        k_elem[wk] = std::move(nv);
                    }
                }
            }

            for (uint32_t v = 0; v < NV; ++v) {
                const uint32_t wk = comp_k[v];
                if (k_fixed[wk]) {
                    built[v]->write(k_val, k_elem[wk]);
                }
            }
        }

        // Global extensionality separation across distinct abstract array IDs:
        // if any two vertices still look extensionally equal, separate them cleanly.
        if (!idx_sort->is_bool_sort() && NV >= 2) {
            std::vector<std::vector<uint32_t>> prim_members(num_prim);
            for (uint32_t v = 0; v < NV; ++v) prim_members[prim_comp[v]].push_back(v);

            auto enum_finite_concrete = [&](auto&& self, Sort* s, size_t max_card,
                                            std::vector<ConcreteVal>& out) -> bool {
                Sort* rs = s->real_sort();
                if (rs->is_bool_sort()) {
                    if (max_card < 2) return false;
                    out.push_back(ConcreteVal::from_scalar(McsatValue::from_bool(false)));
                    out.push_back(ConcreteVal::from_scalar(McsatValue::from_bool(true)));
                    return true;
                }
                if (rs->is_finite_field_sort()) {
                    const BigInt& ord = rs->ff_order();
                    if (!ord.fits_u64()) return false;
                    const uint64_t card = ord.to_u64();
                    if (card == 0 || card > max_card) return false;
                    for (uint64_t i = 0; i < card; ++i) {
                        out.push_back(ConcreteVal::from_scalar(
                            McsatValue::from_int(static_cast<int64_t>(i))));
                    }
                    return true;
                }
                if (rs->is_array_sort()) {
                    std::vector<ConcreteVal> eks, evs;
                    if (!self(self, rs->args()[0], 8, eks)) return false;
                    if (!self(self, rs->args()[1], 8, evs)) return false;
                    uint64_t card = 1;
                    for (size_t i = 0; i < eks.size(); ++i) {
                        if (card > max_card / evs.size()) return false;
                        card *= evs.size();
                    }
                    std::vector<size_t> digits(eks.size(), 0);
                    while (true) {
                        auto arr = std::make_shared<ConcreteArray>();
                        arr->sort = rs;
                        arr->default_val = evs[0];
                        for (size_t i = 0; i < eks.size(); ++i) {
                            if (digits[i] != 0) arr->write(eks[i], evs[digits[i]]);
                        }
                        out.push_back(ConcreteVal::from_array(std::move(arr)));
                        size_t pos = 0;
                        while (pos < digits.size() && ++digits[pos] == evs.size()) {
                            digits[pos] = 0;
                            ++pos;
                        }
                        if (pos == digits.size()) break;
                    }
                    return true;
                }
                return false;
            };
            std::vector<ConcreteVal> finite_idx_dom;
            const bool has_finite_idx_dom =
                (idx_sort->is_array_sort() || idx_sort->is_finite_field_sort()) &&
                enum_finite_concrete(enum_finite_concrete, idx_sort, 16, finite_idx_dom);

            for (uint32_t v1 = 0; v1 < NV; ++v1) {
                for (uint32_t v2 = v1 + 1; v2 < NV; ++v2) {
                    if (!built[v1]->equals_extensional(*built[v2])) continue;
                    const uint32_t pc1 = prim_comp[v1];
                    const uint32_t pc2 = prim_comp[v2];
                    uint32_t target_pc = (pc1 != pc2 && !comp_has_const[pc2]) ? pc2
                                       : (pc1 != pc2 && !comp_has_const[pc1]) ? pc1
                                                                              : UINT32_MAX;
                    if (target_pc != UINT32_MAX) {
                        if (has_finite_idx_dom) {
                            bool resolved = false;
                            // Try every finite index key with an alternative element value without
                            // creating any new collision against other vertices.
                            for (const ConcreteVal& fk : finite_idx_dom) {
                                ConcreteVal cur_e = built[v1]->read(fk);
                                ConcreteVal alt_e = pick_different_val(elem_sort, {cur_e});
                                bool collides = false;
                                for (uint32_t u : prim_members[target_pc]) {
                                    ConcreteArray cand = *built[u];
                                    cand.write(fk, alt_e);
                                    for (uint32_t w = 0; w < NV; ++w) {
                                        if (prim_comp[w] == target_pc) continue;
                                        if (cand.equals_extensional(*built[w])) { collides = true; break; }
                                    }
                                    if (collides) break;
                                }
                                if (!collides) {
                                    for (uint32_t u : prim_members[target_pc]) built[u]->write(fk, alt_e);
                                    resolved = true;
                                    break;
                                }
                            }
                            if (!resolved && finite_idx_dom.size() >= 2) {
                                for (size_t i = 0; i < finite_idx_dom.size() && !resolved; ++i) {
                                    for (size_t j = i + 1; j < finite_idx_dom.size() && !resolved; ++j) {
                                        ConcreteVal a1 = pick_different_val(elem_sort, {built[v1]->read(finite_idx_dom[i])});
                                        ConcreteVal a2 = pick_different_val(elem_sort, {built[v1]->read(finite_idx_dom[j])});
                                        bool collides = false;
                                        for (uint32_t u : prim_members[target_pc]) {
                                            ConcreteArray cand = *built[u];
                                            cand.write(finite_idx_dom[i], a1);
                                            cand.write(finite_idx_dom[j], a2);
                                            for (uint32_t w = 0; w < NV; ++w) {
                                                if (prim_comp[w] == target_pc) continue;
                                                if (cand.equals_extensional(*built[w])) { collides = true; break; }
                                            }
                                            if (collides) break;
                                        }
                                        if (!collides) {
                                            for (uint32_t u : prim_members[target_pc]) {
                                                built[u]->write(finite_idx_dom[i], a1);
                                                built[u]->write(finite_idx_dom[j], a2);
                                            }
                                            resolved = true;
                                        }
                                    }
                                }
                            }
                            if (resolved) continue;
                        }
                        ConcreteVal k_sep = pick_different_val(idx_sort, used_indices);
                        used_indices.push_back(k_sep);
                        ConcreteVal cur_e = built[v1]->read(k_sep);
                        ConcreteVal alt_e = pick_different_val(elem_sort, {cur_e});
                        for (uint32_t u : prim_members[target_pc]) {
                            built[u]->write(k_sep, alt_e);
                        }
                    }
                }
            }
        } else if (idx_sort->is_bool_sort() && NV >= 2 &&
                   bool_comp_k[0].size() == NV && bool_comp_k[1].size() == NV) {
            const ConcreteVal bvals[2] = {
                ConcreteVal::from_scalar(McsatValue::from_bool(false)),
                ConcreteVal::from_scalar(McsatValue::from_bool(true)),
            };
            std::vector<std::vector<uint32_t>> wk_members[2];
            for (int bi = 0; bi < 2; ++bi) {
                wk_members[bi].resize(bool_k_hard[bi].size());
                for (uint32_t v = 0; v < NV; ++v) {
                    wk_members[bi][bool_comp_k[bi][v]].push_back(v);
                }
            }
            auto contains_val = [](const std::vector<ConcreteVal>& vec, const ConcreteVal& val) {
                for (const auto& x : vec) {
                    if (x == val) return true;
                }
                return false;
            };
            for (uint32_t v1 = 0; v1 < NV; ++v1) {
                for (uint32_t v2 = v1 + 1; v2 < NV; ++v2) {
                    if (!built[v1]->equals_extensional(*built[v2])) continue;
                    bool separated = false;
                    // 1. Try shifting a single unconstrained Bool-index weak component.
                    for (int bi = 0; bi < 2 && !separated; ++bi) {
                        if (bool_comp_k[bi][v1] == bool_comp_k[bi][v2]) continue;
                        const uint32_t cands[2] = {v2, v1};
                        for (uint32_t tv : cands) {
                            const uint32_t wk = bool_comp_k[bi][tv];
                            if (bool_k_hard[bi][wk]) continue;
                            std::vector<ConcreteVal> avoid;
                            for (uint32_t u : wk_members[bi][wk]) {
                                const ConcreteVal other_u = built[u]->read(bvals[1 - bi]);
                                for (uint32_t w = 0; w < NV; ++w) {
                                    if (bool_comp_k[bi][w] == wk) continue;
                                    if (built[w]->read(bvals[1 - bi]) == other_u) {
                                        const ConcreteVal wb = built[w]->read(bvals[bi]);
                                        if (!contains_val(avoid, wb)) avoid.push_back(wb);
                                    }
                                }
                            }
                            ConcreteVal alt_e = pick_different_val(elem_sort, avoid);
                            if (!contains_val(avoid, alt_e)) {
                                for (uint32_t u : wk_members[bi][wk]) {
                                    built[u]->write(bvals[bi], alt_e);
                                }
                                separated = true;
                                break;
                            }
                        }
                    }
                    // 2. Simultaneous (false, true) assignment fallback for finite codomains
                    //    (e.g. assigning the 4th (Array Bool Bool) value (true, true)).
                    if (!separated) {
                        const uint32_t cands[2] = {v2, v1};
                        for (uint32_t tv : cands) {
                            const uint32_t wk0 = bool_comp_k[0][tv];
                            const uint32_t wk1 = bool_comp_k[1][tv];
                            if (bool_k_hard[0][wk0] || bool_k_hard[1][wk1]) continue;
                            if (wk_members[0][wk0] != wk_members[1][wk1]) continue;
                            const uint32_t other_v = (tv == v2) ? v1 : v2;
                            if (bool_comp_k[0][other_v] == wk0) continue;
                            std::vector<ConcreteVal> elem_cands;
                            if (elem_sort->is_bool_sort()) {
                                elem_cands.push_back(bvals[0]);
                                elem_cands.push_back(bvals[1]);
                            } else {
                                elem_cands.push_back(default_concrete_val(elem_sort));
                                for (int k = 0; k < 4; ++k) {
                                    ConcreteVal nv = pick_different_val(elem_sort, elem_cands);
                                    if (!contains_val(elem_cands, nv)) elem_cands.push_back(std::move(nv));
                                }
                            }
                            for (const ConcreteVal& e0 : elem_cands) {
                                for (const ConcreteVal& e1 : elem_cands) {
                                    bool collides = false;
                                    for (uint32_t w = 0; w < NV; ++w) {
                                        if (bool_comp_k[0][w] == wk0) continue;
                                        if (built[w]->read(bvals[0]) == e0 && built[w]->read(bvals[1]) == e1) {
                                            collides = true;
                                            break;
                                        }
                                    }
                                    if (!collides) {
                                        for (uint32_t u : wk_members[0][wk0]) {
                                            built[u]->write(bvals[0], e0);
                                            built[u]->write(bvals[1], e1);
                                        }
                                        separated = true;
                                        break;
                                    }
                                }
                                if (separated) break;
                            }
                            if (separated) break;
                        }
                    }
                }
            }
        }

        auto& smap = array_models_[arr_sort];
        for (uint32_t v = 0; v < NV; ++v) {
            smap.emplace(vid_to_id[v], std::move(built[v]));
        }
    }

    // 2. Build concrete lookup tables for all N-arity uninterpreted functions.
    for (const auto& [fn, app_tids] : tracked_uf_apps_) {
        auto& table = uf_models_[fn];
        const auto param_sorts = fn->param_sorts();
        Sort* ret_sort = fn->return_sort()->real_sort();
        for (TermId mt : app_tids) {
            ConcreteVal res;
            if (!get_mcsat_concrete_value(mt, ret_sort, res)) continue;
            const auto& ch = terms.node(mt).children;
            if (ch.size() != param_sorts.size()) continue;
            std::vector<ConcreteVal> args;
            args.reserve(ch.size());
            bool all_ok = true;
            for (size_t i = 0; i < ch.size(); ++i) {
                ConcreteVal av;
                if (!get_mcsat_concrete_value(ch[i], param_sorts[i], av)) {
                    all_ok = false;
                    break;
                }
                args.push_back(std::move(av));
            }
            if (!all_ok) continue;
            bool dup = false;
            for (const auto& existing : table) {
                if (existing.args == args) { dup = true; break; }
            }
            if (!dup) {
                table.push_back(UfModelEntry{std::move(args), std::move(res)});
            }
        }
    }
}

Term* HelixMcsatBridge::concrete_val_to_helix_term(const ConcreteVal& v, Sort* sort) {
    Sort* rs = sort->real_sort();
    if (!v.is_array) {
        if (v.scalar.is_abstract()) {
            return th_.term(th_.get_or_create_model_value(
                "@" + std::to_string(v.scalar.abstract_value()), rs));
        }
        return mcsat_value_to_helix_term(v.scalar, rs);
    }
    assert(rs->is_array_sort() && v.arr != nullptr);
    Sort* idx_s = rs->args()[0]->real_sort();
    Sort* elem_s = rs->args()[1]->real_sort();
    Term* acc = th_.term(th_.get_const_array_fun(rs),
                         concrete_val_to_helix_term(v.arr->default_val, elem_s));
    FunctionSymbol* store_fn = th_.get_store_fun(rs);
    for (const auto& [k, ev] : v.arr->overrides) {
        acc = th_.term(store_fn, acc,
                       concrete_val_to_helix_term(k, idx_s),
                       concrete_val_to_helix_term(ev, elem_s));
    }
    return acc;
}

bool HelixMcsatBridge::model_has_algebraic() const {
    for (const auto& [_, mt] : helix_to_mcsat_var_) {
        McsatValue mv;
        if (solver_.get_value(mt, mv) && mv.is_lp() &&
            mv.lp_value().type == LP_VALUE_ALGEBRAIC) {
            return true;
        }
    }
    for (TermId mt : tracked_uf_app_set_) {
        McsatValue mv;
        if (solver_.get_value(mt, mv) && mv.is_lp() &&
            mv.lp_value().type == LP_VALUE_ALGEBRAIC) {
            return true;
        }
    }
    for (TermId mt : tracked_select_set_) {
        McsatValue mv;
        if (solver_.get_value(mt, mv) && mv.is_lp() &&
            mv.lp_value().type == LP_VALUE_ALGEBRAIC) {
            return true;
        }
    }
    return false;
}

bool HelixMcsatBridge::eval_poly_build(Term* root, EvalCache& cache, RationalPoly& out, bool& ok) {
    root = strip_annots_fast(root);
    if (!root || !ok) return false;

    auto& pmemo = cache.poly_eval.poly_memo;
    if (auto it = pmemo.find(root); it != pmemo.end()) {
        out = it->second;
        return true;
    }

    struct Frame {
        Term* t;
        bool expanded;
    };
    std::vector<Frame> stk;
    stk.push_back(Frame{root, false});

    auto wrap_val = [&](Term* key, const McsatValue& mv) -> RationalPoly {
        if (mv.is_rational()) return RationalPoly::from_rational(mv.to_rational());
        return RationalPoly::from_var(cache.poly_eval.get_or_add_leaf(key, mv));
    };

    while (!stk.empty() && ok) {
        Frame f = stk.back();
        stk.pop_back();
        Term* t = f.t;
        if (pmemo.find(t) != pmemo.end()) continue;

        if (!f.expanded) {
            if (t->is_constant()) {
                pmemo.emplace(t, RationalPoly::from_rational(t->as_const()->rational()));
                continue;
            }
            if (!t->is_application()) { ok = false; return false; }
            if (is_root_obj_term(t)) {
                McsatValue rv;
                if (!root_obj_to_mcsat_value(t, rv)) { ok = false; return false; }
                pmemo.emplace(t, wrap_val(t, rv));
                continue;
            }
            const auto* app = t->as_app();
            FunctionSymbol* fn = app->function();
            if (fn->is_uninterpreted() && app->num_params() == 0) {
                McsatValue av = McsatValue::from_int(0);
                auto it = helix_to_mcsat_var_.find(t);
                if (it != helix_to_mcsat_var_.end()) {
                    McsatValue mv;
                    if (solver_.get_value(it->second, mv) && mv.is_lp()) av = std::move(mv);
                }
                pmemo.emplace(t, wrap_val(t, av));
                continue;
            }
            if (fn->is_uninterpreted()) {
                // N-arity UF application returning Int/Real: evaluate via concrete UF model.
                eval_dag_exact(t, cache, ok);
                if (!ok) return false;
                pmemo.emplace(t, wrap_val(t, cache.arith_memo.at(t)));
                continue;
            }
            const std::string_view nm = fn->name();
            auto ps = app->parameters();
            if (nm == smtlib::ITE) {
                Term* cond = strip_annots_fast(ps[0]);
                eval_dag_exact(cond, cache, ok);
                if (!ok) return false;
                const bool cv = cache.bool_memo.at(cond);
                Term* branch = strip_annots_fast(cv ? ps[1] : ps[2]);
                auto bit = pmemo.find(branch);
                if (bit != pmemo.end()) {
                    pmemo.emplace(t, bit->second);
                } else {
                    stk.push_back(Frame{t, true});
                    stk.push_back(Frame{branch, false});
                }
                continue;
            }
            if (nm == smtlib::PLUS || nm == smtlib::MINUS || nm == smtlib::MUL ||
                nm == smtlib::TO_REAL || nm == smtlib::ABS || nm == smtlib::DIVIDE) {
                stk.push_back(Frame{t, true});
                for (size_t i = ps.size(); i-- > 0;) {
                    Term* ch = strip_annots_fast(ps[i]);
                    if (pmemo.find(ch) == pmemo.end()) {
                        stk.push_back(Frame{ch, false});
                    }
                }
                continue;
            }
            // Non-polynomial leaf (div, mod, to_int): evaluate directly via eval_dag_exact.
            eval_dag_exact(t, cache, ok);
            if (!ok) return false;
            pmemo.emplace(t, wrap_val(t, cache.arith_memo.at(t)));
            continue;
        }

        const auto* app = t->as_app();
        const std::string_view nm = app->function()->name();
        auto ps = app->parameters();
        auto get_p = [&](Term* c) -> const RationalPoly& {
            return pmemo.at(strip_annots_fast(c));
        };

        RationalPoly res = RationalPoly::zero();
        if (nm == smtlib::ITE) {
            const bool cv = cache.bool_memo.at(strip_annots_fast(ps[0]));
            res = get_p(cv ? ps[1] : ps[2]);
        } else if (nm == smtlib::TO_REAL) {
            res = get_p(ps[0]);
        } else if (nm == smtlib::PLUS) {
            res = get_p(ps[0]);
            for (size_t i = 1; i < ps.size(); ++i) res = RationalPoly::add(res, get_p(ps[i]));
        } else if (nm == smtlib::MINUS) {
            if (ps.size() == 1) {
                res = RationalPoly::neg(get_p(ps[0]));
            } else {
                res = get_p(ps[0]);
                for (size_t i = 1; i < ps.size(); ++i) res = RationalPoly::sub(res, get_p(ps[i]));
            }
        } else if (nm == smtlib::MUL) {
            res = get_p(ps[0]);
            for (size_t i = 1; i < ps.size(); ++i) res = RationalPoly::mul(res, get_p(ps[i]));
        } else if (nm == smtlib::DIVIDE) {
            res = get_p(ps[0]);
            bool all_const_nonzero = true;
            for (size_t i = 1; i < ps.size(); ++i) {
                const RationalPoly& dp = get_p(ps[i]);
                if (dp.is_constant() && !dp.const_value().is_zero()) {
                    res = RationalPoly::div_const(res, dp.const_value());
                } else {
                    all_const_nonzero = false;
                    break;
                }
            }
            if (!all_const_nonzero) {
                eval_dag_exact(t, cache, ok);
                if (!ok) return false;
                res = wrap_val(t, cache.arith_memo.at(t));
            }
        } else if (nm == smtlib::ABS) {
            const RationalPoly& ap = get_p(ps[0]);
            int s = 0;
            if (ap.is_constant()) {
                s = ap.const_value().signum();
            } else {
                cache.poly_eval.ensure_init();
                lp_polynomial_t* lp_p = lp_polynomial_new(cache.poly_eval.ctx);
                lp_monomial_t m;
                lp_monomial_construct(cache.poly_eval.ctx, &m);
                for (const auto& mon : ap.num.terms) {
                    lp_monomial_clear(cache.poly_eval.ctx, &m);
                    lp_monomial_set_coefficient(cache.poly_eval.ctx, &m, mon.coeff.raw());
                    for (const auto& [vt, exp] : mon.vars) {
                        lp_monomial_push(&m, cache.poly_eval.leaf_to_lp[term_index(vt)], exp);
                    }
                    lp_polynomial_add_monomial(lp_p, &m);
                }
                lp_monomial_destruct(&m);
                s = lp_polynomial_sgn(lp_p, cache.poly_eval.assign);
                lp_polynomial_delete(lp_p);
            }
            res = (s < 0) ? RationalPoly::neg(ap) : ap;
        }
        pmemo.emplace(t, std::move(res));
    }

    if (!ok) return false;
    out = pmemo.at(root);
    return true;
}

bool HelixMcsatBridge::eval_poly_cmp_sign(Term* lhs, Term* rhs, EvalCache& cache,
                                          int& out_sgn, bool& ok) {
    RationalPoly lp, rp;
    if (!eval_poly_build(lhs, cache, lp, ok) || !eval_poly_build(rhs, cache, rp, ok)) {
        return false;
    }
    RationalPoly diff = RationalPoly::sub(lp, rp);
    if (diff.is_constant()) {
        out_sgn = diff.const_value().signum();
        return true;
    }
    cache.poly_eval.ensure_init();
    lp_polynomial_t* p = lp_polynomial_new(cache.poly_eval.ctx);
    lp_monomial_t m;
    lp_monomial_construct(cache.poly_eval.ctx, &m);
    for (const auto& mon : diff.num.terms) {
        lp_monomial_clear(cache.poly_eval.ctx, &m);
        lp_monomial_set_coefficient(cache.poly_eval.ctx, &m, mon.coeff.raw());
        for (const auto& [vt, exp] : mon.vars) {
            lp_monomial_push(&m, cache.poly_eval.leaf_to_lp[term_index(vt)], exp);
        }
        lp_polynomial_add_monomial(p, &m);
    }
    lp_monomial_destruct(&m);
    out_sgn = lp_polynomial_sgn(p, cache.poly_eval.assign);
    lp_polynomial_delete(p);
    return true;
}

McsatValue HelixMcsatBridge::eval_rp_in_model(const RationalPoly& rp) const {
    auto eval_var_rec = [&](auto&& self, TermId vr, int depth) -> McsatValue {
        McsatValue vm;
        if (solver_.get_value(vr, vm) && vm.is_lp()) return vm;
        const auto& terms = solver_.terms();
        const TermKind kind = terms.kind(vr);
        if (kind == TermKind::ARITH_CONST) {
            return McsatValue::from_rational(terms.node(vr).const_val);
        }
        if (depth < 32 && kind == TermKind::UF_APP) {
            const TermNode& n = terms.node(vr);
            FunctionSymbol* fn = nullptr;
            for (const auto& [cand_fn, fid] : helix_func_to_mcsat_) {
                if (fid == n.func_id) {
                    fn = cand_fn;
                    break;
                }
            }
            if (fn) {
                if (auto ufit = uf_models_.find(fn); ufit != uf_models_.end()) {
                    const auto param_sorts = fn->param_sorts();
                    if (n.children.size() == param_sorts.size()) {
                        std::vector<ConcreteVal> args;
                        args.reserve(n.children.size());
                        bool all_ok = true;
                        for (size_t i = 0; i < n.children.size(); ++i) {
                            Sort* ps = param_sorts[i]->real_sort();
                            if (ps->is_int_sort() || ps->is_real_sort()) {
                                args.push_back(ConcreteVal::from_scalar(self(self, n.children[i], depth + 1)));
                            } else {
                                ConcreteVal av;
                                if (!get_mcsat_concrete_value(n.children[i], ps, av)) {
                                    all_ok = false;
                                    break;
                                }
                                args.push_back(std::move(av));
                            }
                        }
                        if (all_ok) {
                            for (const auto& e : ufit->second) {
                                if (e.args == args && e.result.scalar.is_lp()) {
                                    return e.result.scalar;
                                }
                            }
                        }
                    }
                }
            }
        }
        if (depth < 32 && kind == TermKind::SELECT) {
            auto find_helix_sort = [&](McsatSortId sid) -> Sort* {
                for (const auto& [cand_s, msid] : helix_sort_to_mcsat_) {
                    if (msid == sid) return cand_s;
                }
                return nullptr;
            };
            auto eval_concrete_rec = [&](auto&& creec, TermId tid, Sort* sort, int d,
                                         ConcreteVal& out) -> bool {
                if (!sort || d >= 32) return false;
                Sort* rs = sort->real_sort();
                if (rs->is_int_sort() || rs->is_real_sort()) {
                    out = ConcreteVal::from_scalar(self(self, tid, d));
                    return out.scalar.is_lp();
                }
                if (get_mcsat_concrete_value(tid, rs, out)) return true;
                if (!rs->is_array_sort()) return false;
                const TermNode& tn = terms.node(tid);
                if (tn.kind == TermKind::STORE && tn.children.size() == 3) {
                    ConcreteVal base, iv, vv;
                    if (!creec(creec, tn.children[0], rs, d + 1, base) || !base.is_array || !base.arr) {
                        return false;
                    }
                    if (!creec(creec, tn.children[1], rs->args()[0], d + 1, iv)) return false;
                    if (!creec(creec, tn.children[2], rs->args()[1], d + 1, vv)) return false;
                    auto copy = std::make_shared<ConcreteArray>(*base.arr);
                    copy->write(iv, vv);
                    out = ConcreteVal::from_array(std::move(copy));
                    return true;
                }
                if (tn.kind == TermKind::CONST_ARRAY && tn.children.size() == 1) {
                    ConcreteVal dv;
                    if (!creec(creec, tn.children[0], rs->args()[1], d + 1, dv)) return false;
                    auto ca = std::make_shared<ConcreteArray>();
                    ca->sort = rs;
                    ca->default_val = std::move(dv);
                    out = ConcreteVal::from_array(std::move(ca));
                    return true;
                }
                if (tn.kind == TermKind::SELECT && tn.children.size() == 2) {
                    Sort* inner_arr_s = find_helix_sort(terms.sort_of(tn.children[0]));
                    ConcreteVal av, iv;
                    if (!inner_arr_s || !inner_arr_s->is_array_sort()) return false;
                    if (!creec(creec, tn.children[0], inner_arr_s, d + 1, av) || !av.is_array || !av.arr) {
                        return false;
                    }
                    if (!creec(creec, tn.children[1], inner_arr_s->args()[0], d + 1, iv)) return false;
                    out = av.arr->read(iv);
                    return true;
                }
                if (tn.kind == TermKind::UNINTERP_VAR) {
                    out = default_concrete_val(rs);
                    return true;
                }
                return false;
            };
            const TermNode& n = terms.node(vr);
            if (n.children.size() == 2) {
                Sort* arr_sort = find_helix_sort(terms.sort_of(n.children[0]));
                ConcreteVal av, iv;
                if (arr_sort && arr_sort->is_array_sort() &&
                    eval_concrete_rec(eval_concrete_rec, n.children[0], arr_sort, depth + 1, av) &&
                    av.is_array && av.arr &&
                    eval_concrete_rec(eval_concrete_rec, n.children[1], arr_sort->args()[0], depth + 1, iv)) {
                    ConcreteVal elem = av.arr->read(iv);
                    if (!elem.is_array && elem.scalar.is_lp()) {
                        return elem.scalar;
                    }
                }
            }
        }
        if (depth < 32 && kind == TermKind::ARITH_ITE) {
            const TermNode& n = solver_.terms().node(vr);
            TermId c = n.children[0];
            bool cval = false;
            McsatValue cm;
            if (solver_.get_value(unsigned_term(c), cm) && cm.is_bool()) {
                cval = is_neg_term(c) ? !cm.bool_value() : cm.bool_value();
            } else {
                const TermId pc = unsigned_term(c);
                const TermKind pk = solver_.terms().kind(pc);
                if (pk == TermKind::POLY_EQ0 || pk == TermKind::POLY_GE0) {
                    const RationalPoly pr{solver_.terms().node(pc).poly, BigInt(1)};
                    lp_value_t sv;
                    lp_value_construct_zero(&sv);
                    lp_value_t mv, pw, t2;
                    lp_value_construct_none(&mv);
                    lp_value_construct_none(&pw);
                    lp_value_construct_none(&t2);
                    for (const auto& m : pr.num.terms) {
                        lp_value_assign_raw(&mv, LP_VALUE_INTEGER, m.coeff.raw());
                        for (const auto& [cv, e] : m.vars) {
                            McsatValue cvm = self(self, cv, depth + 1);
                            lp_value_pow(&pw, &cvm.lp_value(), e);
                            normalize_lp_value(pw);
                            lp_value_mul(&t2, &mv, &pw);
                            normalize_lp_value(t2);
                            lp_value_swap(&mv, &t2);
                        }
                        lp_value_add(&t2, &sv, &mv);
                        normalize_lp_value(t2);
                        lp_value_swap(&sv, &t2);
                    }
                    int sgn = lp_value_sgn(&sv);
                    lp_value_destruct(&t2);
                    lp_value_destruct(&pw);
                    lp_value_destruct(&mv);
                    lp_value_destruct(&sv);
                    cval = (pk == TermKind::POLY_EQ0) ? (sgn == 0) : (sgn >= 0);
                    if (is_neg_term(c)) cval = !cval;
                }
            }
            const RationalPoly& br = cval ? n.ite_then : n.ite_else;
            lp_value_t s, mv, pw, t2;
            lp_value_construct_zero(&s);
            lp_value_construct_none(&mv);
            lp_value_construct_none(&pw);
            lp_value_construct_none(&t2);
            for (const auto& m : br.num.terms) {
                lp_value_assign_raw(&mv, LP_VALUE_INTEGER, m.coeff.raw());
                for (const auto& [bv, e] : m.vars) {
                    McsatValue bvm = self(self, bv, depth + 1);
                    lp_value_pow(&pw, &bvm.lp_value(), e);
                    normalize_lp_value(pw);
                    lp_value_mul(&t2, &mv, &pw);
                    normalize_lp_value(t2);
                    lp_value_swap(&mv, &t2);
                }
                lp_value_add(&t2, &s, &mv);
                normalize_lp_value(t2);
                lp_value_swap(&s, &t2);
            }
            if (!br.den.is_one()) {
                lp_value_assign_raw(&mv, LP_VALUE_INTEGER, br.den.raw());
                lp_value_div(&t2, &s, &mv);
                normalize_lp_value(t2);
                lp_value_swap(&s, &t2);
            }
            lp_value_destruct(&t2);
            lp_value_destruct(&pw);
            lp_value_destruct(&mv);
            McsatValue out = McsatValue::from_lp(s);
            lp_value_destruct(&s);
            return out;
        }
        return McsatValue::from_int(0);
    };
    lp_value_t s, mv, pw, t2;
    lp_value_construct_zero(&s);
    lp_value_construct_none(&mv);
    lp_value_construct_none(&pw);
    lp_value_construct_none(&t2);
    for (const auto& m : rp.num.terms) {
        lp_value_assign_raw(&mv, LP_VALUE_INTEGER, m.coeff.raw());
        for (const auto& [vr, e] : m.vars) {
            McsatValue vm = eval_var_rec(eval_var_rec, vr, 0);
            lp_value_pow(&pw, &vm.lp_value(), e);
            normalize_lp_value(pw);
            lp_value_mul(&t2, &mv, &pw);
            normalize_lp_value(t2);
            lp_value_swap(&mv, &t2);
        }
        lp_value_add(&t2, &s, &mv);
        normalize_lp_value(t2);
        lp_value_swap(&s, &t2);
    }
    if (!rp.den.is_one()) {
        lp_value_t dv;
        lp_value_construct(&dv, LP_VALUE_INTEGER, rp.den.raw());
        lp_value_div(&t2, &s, &dv);
        normalize_lp_value(t2);
        lp_value_swap(&s, &t2);
        lp_value_destruct(&dv);
    }
    McsatValue res = McsatValue::from_lp(s);
    lp_value_destruct(&t2);
    lp_value_destruct(&pw);
    lp_value_destruct(&mv);
    lp_value_destruct(&s);
    return res;
}

void HelixMcsatBridge::eval_dag_exact(Term* root, EvalCache& cache, bool& ok) {
    root = strip_annots_fast(root);
    if (!root || !ok) return;

    auto is_cached = [&](Term* t) -> bool {
        Sort* rs = t->sort()->real_sort();
        if (rs->is_bool_sort()) return cache.bool_memo.find(t) != cache.bool_memo.end();
        if (rs->is_int_sort() || rs->is_real_sort()) return cache.arith_memo.find(t) != cache.arith_memo.end();
        return cache.term_memo.find(t) != cache.term_memo.end();
    };
    if (is_cached(root)) return;

    struct Frame {
        Term* t;
        bool expanded;
    };
    std::vector<Frame> stk;
    stk.push_back(Frame{root, false});

    while (!stk.empty() && ok) {
        Frame f = stk.back();
        stk.pop_back();
        Term* t = f.t;

        if (is_cached(t)) continue;

        Sort* rs = t->sort()->real_sort();
        const bool is_bool_sort = rs->is_bool_sort();
        const bool is_arith_sort = rs->is_int_sort() || rs->is_real_sort();

        if (!f.expanded) {
            if (t->is_constant()) {
                if (rs->is_finite_field_sort()) {
                    cache.term_memo.emplace(
                        t, ConcreteVal::from_scalar(McsatValue::from_bigint(
                               ff_norm(t->as_const()->as_bigint(), rs->ff_order()))));
                } else {
                    cache.arith_memo.emplace(t, McsatValue::from_rational(t->as_const()->rational()));
                }
                continue;
            }
            if (!t->is_application()) {
                ok = false;
                return;
            }
            const auto* app = t->as_app();
            FunctionSymbol* fn = app->function();
            if (is_root_obj_term(t)) {
                McsatValue rv;
                if (!root_obj_to_mcsat_value(t, rv)) {
                    ok = false;
                    return;
                }
                cache.arith_memo.emplace(t, std::move(rv));
                continue;
            }
            if (fn->is_uninterpreted() && app->num_params() == 0) {
                auto it = helix_to_mcsat_var_.find(t);
                if (is_bool_sort) {
                    bool bv = false;
                    if (it != helix_to_mcsat_var_.end()) {
                        McsatValue mv;
                        if (solver_.get_value(it->second, mv) && mv.is_bool()) bv = mv.bool_value();
                    }
                    cache.bool_memo.emplace(t, bv);
                } else if (is_arith_sort) {
                    McsatValue av = McsatValue::from_int(0);
                    if (it != helix_to_mcsat_var_.end()) {
                        McsatValue mv;
                        if (solver_.get_value(it->second, mv) && mv.is_lp()) av = std::move(mv);
                    }
                    cache.arith_memo.emplace(t, std::move(av));
                } else {
                    ConcreteVal cv = default_concrete_val(rs);
                    if (it != helix_to_mcsat_var_.end()) {
                        ConcreteVal mv;
                        if (get_mcsat_concrete_value(it->second, rs, mv)) cv = std::move(mv);
                    }
                    cache.term_memo.emplace(t, std::move(cv));
                }
                continue;
            }
            const std::string_view nm = fn->name();
            if (!fn->is_uninterpreted()) {
                if (is_bool_sort && nm == "true") {
                    cache.bool_memo.emplace(t, true);
                    continue;
                }
                if (is_bool_sort && nm == "false") {
                    cache.bool_memo.emplace(t, false);
                    continue;
                }
                if (is_bool_sort && nm == smtlib::DISTINCT && app->num_params() > 2 &&
                    app->param(0)->sort()->real_sort()->is_bool_sort()) {
                    cache.bool_memo.emplace(t, false);
                    continue;
                }
            }

            // When the model contains algebraic numbers, evaluate polynomial comparisons
            // directly via LibPoly multivariate lp_polynomial_sgn to avoid exponential
            // resultant degree blowup from repeated lp_value_add/mul.
            if (!fn->is_uninterpreted() && is_bool_sort && cache.use_poly_cmp && app->num_params() >= 2 &&
                app->param(0)->sort()->real_sort()->is_numeric_sort() &&
                (nm == smtlib::EQUALS || nm == smtlib::DISTINCT ||
                 nm == smtlib::LT || nm == smtlib::LEQ ||
                 nm == smtlib::GT || nm == smtlib::GEQ)) {
                auto ps = app->parameters();
                bool res = true;
                if (nm == smtlib::EQUALS) {
                    for (size_t i = 0; i + 1 < ps.size() && res; ++i) {
                        int sgn = 0;
                        if (!eval_poly_cmp_sign(ps[i], ps[i + 1], cache, sgn, ok)) return;
                        if (sgn != 0) res = false;
                    }
                } else if (nm == smtlib::DISTINCT) {
                    for (size_t i = 0; i < ps.size() && res; ++i) {
                        for (size_t j = i + 1; j < ps.size(); ++j) {
                            int sgn = 0;
                            if (!eval_poly_cmp_sign(ps[i], ps[j], cache, sgn, ok)) return;
                            if (sgn == 0) { res = false; break; }
                        }
                    }
                } else {
                    for (size_t i = 0; i + 1 < ps.size() && res; ++i) {
                        int sgn = 0;
                        if (!eval_poly_cmp_sign(ps[i], ps[i + 1], cache, sgn, ok)) return;
                        bool holds = (nm == smtlib::LT)  ? (sgn < 0)
                                   : (nm == smtlib::LEQ) ? (sgn <= 0)
                                   : (nm == smtlib::GT)  ? (sgn > 0)
                                                         : (sgn >= 0);
                        if (!holds) res = false;
                    }
                }
                cache.bool_memo.emplace(t, res);
                continue;
            }

            stk.push_back(Frame{t, true});
            auto ps = app->parameters();
            for (size_t i = ps.size(); i-- > 0;) {
                Term* child = strip_annots_fast(ps[i]);
                if (!is_cached(child)) {
                    stk.push_back(Frame{child, false});
                }
            }
            continue;
        }

        const auto* app = t->as_app();
        FunctionSymbol* fn = app->function();
        const std::string_view nm = fn->name();
        auto ps = app->parameters();

        auto get_b = [&](Term* c) -> bool {
            return cache.bool_memo.at(strip_annots_fast(c));
        };
        auto get_a = [&](Term* c) -> const McsatValue& {
            return cache.arith_memo.at(strip_annots_fast(c));
        };
        auto get_t = [&](Term* c) -> const ConcreteVal& {
            return cache.term_memo.at(strip_annots_fast(c));
        };
        auto get_concrete = [&](Term* c) -> ConcreteVal {
            c = strip_annots_fast(c);
            Sort* cs = c->sort()->real_sort();
            if (cs->is_bool_sort()) return ConcreteVal::from_scalar(McsatValue::from_bool(cache.bool_memo.at(c)));
            if (cs->is_int_sort() || cs->is_real_sort()) return ConcreteVal::from_scalar(cache.arith_memo.at(c));
            return cache.term_memo.at(c);
        };
        auto store_concrete_result = [&](const ConcreteVal& cv) {
            if (is_bool_sort) {
                cache.bool_memo.emplace(t, cv.scalar.bool_value());
            } else if (is_arith_sort) {
                cache.arith_memo.emplace(t, cv.scalar);
            } else {
                cache.term_memo.emplace(t, cv);
            }
        };

        // Evaluate N-arity uninterpreted function application via concrete UF model table.
        if (fn->is_uninterpreted()) {
            std::vector<ConcreteVal> arg_vals;
            arg_vals.reserve(ps.size());
            for (Term* p : ps) arg_vals.push_back(get_concrete(p));
            ConcreteVal res = default_concrete_val(rs);
            if (auto ufit = uf_models_.find(fn); ufit != uf_models_.end()) {
                for (const auto& entry : ufit->second) {
                    if (entry.args == arg_vals) {
                        res = entry.result;
                        break;
                    }
                }
            }
            store_concrete_result(res);
            continue;
        }

        // Evaluate array operations (SELECT / STORE / CONST_ARRAY).
        if (nm == smtlib::SELECT) {
            const ConcreteVal& av = get_t(ps[0]);
            ConcreteVal iv = get_concrete(ps[1]);
            assert(av.is_array && av.arr != nullptr);
            store_concrete_result(av.arr->read(iv));
            continue;
        }
        if (nm == smtlib::STORE) {
            const ConcreteVal& av = get_t(ps[0]);
            ConcreteVal iv = get_concrete(ps[1]);
            ConcreteVal vv = get_concrete(ps[2]);
            assert(av.is_array && av.arr != nullptr);
            auto copy = std::make_shared<ConcreteArray>(*av.arr);
            copy->write(iv, vv);
            cache.term_memo.emplace(t, ConcreteVal::from_array(std::move(copy)));
            continue;
        }
        if (nm == smtlib::CONST_SYM && rs->is_array_sort()) {
            ConcreteVal dv = get_concrete(ps[0]);
            auto ca = std::make_shared<ConcreteArray>();
            ca->sort = rs;
            ca->default_val = std::move(dv);
            cache.term_memo.emplace(t, ConcreteVal::from_array(std::move(ca)));
            continue;
        }

        if (is_bool_sort) {
            bool res = false;
            if (nm == smtlib::NOT) {
                res = !get_b(ps[0]);
            } else if (nm == smtlib::AND) {
                res = true;
                for (Term* p : ps) {
                    if (!get_b(p)) { res = false; break; }
                }
            } else if (nm == smtlib::OR) {
                res = false;
                for (Term* p : ps) {
                    if (get_b(p)) { res = true; break; }
                }
            } else if (nm == smtlib::XOR) {
                res = false;
                for (Term* p : ps) res ^= get_b(p);
            } else if (nm == smtlib::IMPLIES) {
                res = get_b(ps.back());
                for (size_t i = 0; i + 1 < ps.size(); ++i) {
                    if (!get_b(ps[i])) { res = true; break; }
                }
            } else if (nm == smtlib::ITE) {
                res = get_b(ps[0]) ? get_b(ps[1]) : get_b(ps[2]);
            } else if (nm == smtlib::EQUALS) {
                res = true;
                Sort* ps0_rs = ps[0]->sort()->real_sort();
                if (ps0_rs->is_bool_sort()) {
                    const bool first = get_b(ps[0]);
                    for (size_t i = 1; i < ps.size(); ++i) {
                        if (get_b(ps[i]) != first) { res = false; break; }
                    }
                } else if (ps0_rs->is_int_sort() || ps0_rs->is_real_sort()) {
                    const McsatValue& first = get_a(ps[0]);
                    for (size_t i = 1; i < ps.size(); ++i) {
                        if (!(get_a(ps[i]) == first)) { res = false; break; }
                    }
                } else {
                    const ConcreteVal& first = get_t(ps[0]);
                    for (size_t i = 1; i < ps.size(); ++i) {
                        if (!(get_t(ps[i]) == first)) { res = false; break; }
                    }
                }
            } else if (nm == smtlib::DISTINCT) {
                Sort* ps0_rs = ps[0]->sort()->real_sort();
                if (ps.size() <= 1) {
                    res = true;
                } else if (ps0_rs->is_bool_sort()) {
                    res = (ps.size() <= 2) && (get_b(ps[0]) != get_b(ps[1]));
                } else if (ps0_rs->is_int_sort() || ps0_rs->is_real_sort()) {
                    res = true;
                    for (size_t i = 0; i < ps.size() && res; ++i) {
                        const McsatValue& vi = get_a(ps[i]);
                        for (size_t j = i + 1; j < ps.size(); ++j) {
                            if (vi == get_a(ps[j])) { res = false; break; }
                        }
                    }
                } else {
                    res = true;
                    for (size_t i = 0; i < ps.size() && res; ++i) {
                        const ConcreteVal& vi = get_t(ps[i]);
                        for (size_t j = i + 1; j < ps.size(); ++j) {
                            if (vi == get_t(ps[j])) { res = false; break; }
                        }
                    }
                }
            } else if (nm == smtlib::LT || nm == smtlib::LEQ || nm == smtlib::GT || nm == smtlib::GEQ) {
                res = true;
                for (size_t i = 0; i + 1 < ps.size(); ++i) {
                    const McsatValue& prev = get_a(ps[i]);
                    const McsatValue& cur = get_a(ps[i + 1]);
                    const int cmp = lp_value_cmp(&prev.lp_value(), &cur.lp_value());
                    bool holds = (nm == smtlib::LT)  ? (cmp < 0)
                               : (nm == smtlib::LEQ) ? (cmp <= 0)
                               : (nm == smtlib::GT)  ? (cmp > 0)
                                                     : (cmp >= 0);
                    if (!holds) { res = false; break; }
                }
            } else if (nm == smtlib::IS_INT) {
                res = get_a(ps[0]).is_integer();
            } else if (nm == smtlib::DIVISIBLE) {
                BigInt n(fn->indices()[0]);
                const McsatValue& v = get_a(ps[0]);
                if (!v.is_integer()) { ok = false; return; }
                BigInt av = v.to_bigint();
                res = n.is_zero() ? av.is_zero() : (av % n).is_zero();
            } else {
                ok = false;
                return;
            }
            cache.bool_memo.emplace(t, res);
        } else if (is_arith_sort) {
            McsatValue acc = McsatValue::from_int(0);
            if (nm == smtlib::PLUS) {
                acc = get_a(ps[0]);
                lp_value_t tmp;
                lp_value_construct_none(&tmp);
                for (size_t i = 1; i < ps.size(); ++i) {
                    lp_value_add(&tmp, &acc.lp_value(), &get_a(ps[i]).lp_value());
                    normalize_lp_value(tmp);
                    lp_value_swap(&acc.lp_value(), &tmp);
                }
                lp_value_destruct(&tmp);
            } else if (nm == smtlib::MINUS) {
                acc = get_a(ps[0]);
                lp_value_t tmp;
                lp_value_construct_none(&tmp);
                if (ps.size() == 1) {
                    normalize_lp_value(acc.lp_value());
                    lp_value_neg(&tmp, &acc.lp_value());
                    normalize_lp_value(tmp);
                    lp_value_swap(&acc.lp_value(), &tmp);
                } else {
                    for (size_t i = 1; i < ps.size(); ++i) {
                        lp_value_sub(&tmp, &acc.lp_value(), &get_a(ps[i]).lp_value());
                        normalize_lp_value(tmp);
                        lp_value_swap(&acc.lp_value(), &tmp);
                    }
                }
                lp_value_destruct(&tmp);
            } else if (nm == smtlib::MUL) {
                acc = get_a(ps[0]);
                lp_value_t tmp;
                lp_value_construct_none(&tmp);
                for (size_t i = 1; i < ps.size(); ++i) {
                    lp_value_mul(&tmp, &acc.lp_value(), &get_a(ps[i]).lp_value());
                    normalize_lp_value(tmp);
                    lp_value_swap(&acc.lp_value(), &tmp);
                }
                lp_value_destruct(&tmp);
            } else if (nm == smtlib::DIVIDE) {
                acc = get_a(ps[0]);
                lp_value_t tmp;
                lp_value_construct_none(&tmp);
                for (size_t i = 1; i < ps.size(); ++i) {
                    const McsatValue& v = get_a(ps[i]);
                    if (lp_value_sgn(&v.lp_value()) == 0) {
                        McsatValue found = McsatValue::from_int(0);
                        for (const auto& entry : rdiv_entries_) {
                            McsatValue qv;
                            if (solver_.get_value(entry.q_var, qv) && qv.is_lp()) {
                                McsatValue eb = eval_rp_in_model(entry.b);
                                if (lp_value_sgn(&eb.lp_value()) == 0) {
                                    McsatValue ea = eval_rp_in_model(entry.a);
                                    if (ea == acc) {
                                        found = std::move(qv);
                                        break;
                                    }
                                }
                            }
                        }
                        acc = std::move(found);
                    } else {
                        lp_value_div(&tmp, &acc.lp_value(), &v.lp_value());
                        normalize_lp_value(tmp);
                        lp_value_swap(&acc.lp_value(), &tmp);
                    }
                }
                lp_value_destruct(&tmp);
            } else if (nm == smtlib::DIV || nm == smtlib::MOD) {
                acc = get_a(ps[0]);
                for (size_t i = 1; i < ps.size(); ++i) {
                    const McsatValue& v = get_a(ps[i]);
                    if (!acc.is_integer() || !v.is_integer()) {
                        ok = false;
                        return;
                    }
                    BigInt a_z = acc.to_bigint();
                    BigInt b_z = v.to_bigint();
                    if (b_z.is_zero()) {
                        McsatValue found = McsatValue::from_int(0);
                        for (const auto& entry : idiv_entries_) {
                            McsatValue eb = eval_rp_in_model(entry.b);
                            McsatValue ea = eval_rp_in_model(entry.a);
                            if (eb.is_integer() && ea.is_integer() &&
                                eb.to_bigint().is_zero() && ea.to_bigint() == a_z) {
                                TermId tv = (nm == smtlib::DIV) ? entry.q_var : entry.r_var;
                                McsatValue qv;
                                if (solver_.get_value(tv, qv) && qv.is_lp()) {
                                    found = std::move(qv);
                                    break;
                                }
                            }
                        }
                        acc = std::move(found);
                    } else {
                        BigInt r = (nm == smtlib::DIV) ? BigInt::smt_div(a_z, b_z)
                                                       : BigInt::smt_mod(a_z, b_z);
                        acc = McsatValue::from_bigint(r);
                    }
                }
            } else if (nm == smtlib::ABS) {
                acc = get_a(ps[0]);
                if (lp_value_sgn(&acc.lp_value()) < 0) {
                    normalize_lp_value(acc.lp_value());
                    lp_value_t neg;
                    lp_value_construct_none(&neg);
                    lp_value_neg(&neg, &acc.lp_value());
                    normalize_lp_value(neg);
                    lp_value_swap(&acc.lp_value(), &neg);
                    lp_value_destruct(&neg);
                }
            } else if (nm == smtlib::TO_REAL) {
                acc = get_a(ps[0]);
            } else if (nm == smtlib::TO_INT) {
                acc = McsatValue::from_bigint(get_a(ps[0]).to_bigint());
            } else if (nm == smtlib::ITE) {
                acc = get_b(ps[0]) ? get_a(ps[1]) : get_a(ps[2]);
            } else {
                ok = false;
                return;
            }
            cache.arith_memo.emplace(t, std::move(acc));
        } else if (rs->is_finite_field_sort()) {
            const BigInt& mod_p = rs->ff_order();
            BigInt acc = BigInt::zero();
            if (nm == smtlib::FF_ADD) {
                acc = ff_norm(get_t(ps[0]).scalar.to_bigint(), mod_p);
                for (size_t i = 1; i < ps.size(); ++i) {
                    acc = ff_add(acc, get_t(ps[i]).scalar.to_bigint(), mod_p);
                }
            } else if (nm == smtlib::FF_SUB) {
                acc = ff_norm(get_t(ps[0]).scalar.to_bigint(), mod_p);
                for (size_t i = 1; i < ps.size(); ++i) {
                    acc = ff_sub(acc, get_t(ps[i]).scalar.to_bigint(), mod_p);
                }
            } else if (nm == smtlib::FF_NEG) {
                acc = ff_neg(get_t(ps[0]).scalar.to_bigint(), mod_p);
            } else if (nm == smtlib::FF_MUL) {
                acc = ff_norm(get_t(ps[0]).scalar.to_bigint(), mod_p);
                for (size_t i = 1; i < ps.size(); ++i) {
                    acc = ff_mul(acc, get_t(ps[i]).scalar.to_bigint(), mod_p);
                }
            } else if (nm == smtlib::FF_BITSUM) {
                BigInt weight = BigInt::one();
                const BigInt two(2);
                for (size_t i = 0; i < ps.size(); ++i) {
                    acc = ff_add(acc, ff_mul(get_t(ps[i]).scalar.to_bigint(), weight, mod_p), mod_p);
                    weight = ff_mul(weight, two, mod_p);
                }
            } else if (nm == smtlib::ITE) {
                acc = ff_norm((get_b(ps[0]) ? get_t(ps[1]) : get_t(ps[2])).scalar.to_bigint(), mod_p);
            } else {
                ok = false;
                return;
            }
            cache.term_memo.emplace(t, ConcreteVal::from_scalar(McsatValue::from_bigint(acc)));
        } else {
            // UNINTERP / ARRAY term-level ITE
            if (nm == smtlib::ITE) {
                cache.term_memo.emplace(t, get_b(ps[0]) ? get_t(ps[1]) : get_t(ps[2]));
            } else {
                ok = false;
                return;
            }
        }
    }
}

HelixMcsatBridge::ConcreteVal HelixMcsatBridge::eval_term_root(Term* t, EvalCache& cache, bool& ok) {
    Term* norm = normalize_helix_term(t);
    eval_dag_exact(norm, cache, ok);
    if (!ok) return default_concrete_val(t->sort());
    auto it = cache.term_memo.find(norm);
    if (it == cache.term_memo.end()) { ok = false; return default_concrete_val(t->sort()); }
    return it->second;
}

bool HelixMcsatBridge::eval_bool_root(Term* t, EvalCache& cache, bool& ok) {
    Term* norm = normalize_helix_term(t);
    eval_dag_exact(norm, cache, ok);
    if (!ok) return false;
    auto it = cache.bool_memo.find(norm);
    if (it == cache.bool_memo.end()) { ok = false; return false; }
    return it->second;
}

McsatValue HelixMcsatBridge::eval_arith_root(Term* t, EvalCache& cache, bool& ok) {
    Term* norm = normalize_helix_term(t);
    eval_dag_exact(norm, cache, ok);
    if (!ok) return McsatValue::from_int(0);
    auto it = cache.arith_memo.find(norm);
    if (it == cache.arith_memo.end()) { ok = false; return McsatValue::from_int(0); }
    return it->second;
}

namespace {

bool parse_univariate_poly_rec(const Term* t,
                               const TermVariable*& var_out,
                               std::vector<Rational>& coeffs_out,
                               int depth) {
    if (!t || depth > 128) return false;
    while (t->is_annotated()) t = t->as_annot()->subterm();

    if (t->is_constant()) {
        if (!t->sort()->real_sort()->is_numeric_sort()) return false;
        coeffs_out = {t->as_const()->rational()};
        return true;
    }
    if (t->is_variable()) {
        const TermVariable* tv = t->as_var();
        if (!tv->sort()->real_sort()->is_numeric_sort()) return false;
        if (!var_out) var_out = tv;
        else if (var_out != tv) return false;
        coeffs_out = {Rational::zero(), Rational::one()};
        return true;
    }
    if (!t->is_application()) return false;

    const auto* app = t->as_app();
    const std::string_view nm = app->function()->name();
    auto ps = app->parameters();
    if (ps.empty()) return false;

    auto trim = [](std::vector<Rational>& c) {
        while (c.size() > 1 && c.back().is_zero()) c.pop_back();
    };
    auto add_into = [&](std::vector<Rational>& dst, const std::vector<Rational>& src, bool sub) {
        if (dst.size() < src.size()) dst.resize(src.size(), Rational::zero());
        for (size_t i = 0; i < src.size(); ++i) {
            dst[i] = sub ? dst[i].sub(src[i]) : dst[i].add(src[i]);
        }
        trim(dst);
    };

    if (nm == smtlib::TO_REAL && ps.size() == 1) {
        return parse_univariate_poly_rec(ps[0], var_out, coeffs_out, depth + 1);
    }
    if (nm == smtlib::PLUS) {
        if (!parse_univariate_poly_rec(ps[0], var_out, coeffs_out, depth + 1)) return false;
        for (size_t i = 1; i < ps.size(); ++i) {
            std::vector<Rational> rhs;
            if (!parse_univariate_poly_rec(ps[i], var_out, rhs, depth + 1)) return false;
            add_into(coeffs_out, rhs, false);
        }
        return true;
    }
    if (nm == smtlib::MINUS) {
        if (!parse_univariate_poly_rec(ps[0], var_out, coeffs_out, depth + 1)) return false;
        if (ps.size() == 1) {
            for (Rational& c : coeffs_out) c = c.negate();
            return true;
        }
        for (size_t i = 1; i < ps.size(); ++i) {
            std::vector<Rational> rhs;
            if (!parse_univariate_poly_rec(ps[i], var_out, rhs, depth + 1)) return false;
            add_into(coeffs_out, rhs, true);
        }
        return true;
    }
    if (nm == smtlib::MUL) {
        if (!parse_univariate_poly_rec(ps[0], var_out, coeffs_out, depth + 1)) return false;
        for (size_t i = 1; i < ps.size(); ++i) {
            std::vector<Rational> rhs;
            if (!parse_univariate_poly_rec(ps[i], var_out, rhs, depth + 1)) return false;
            if (coeffs_out.size() + rhs.size() > 66) return false;
            std::vector<Rational> prod(coeffs_out.size() + rhs.size() - 1, Rational::zero());
            for (size_t a = 0; a < coeffs_out.size(); ++a) {
                if (coeffs_out[a].is_zero()) continue;
                for (size_t b = 0; b < rhs.size(); ++b) {
                    if (rhs[b].is_zero()) continue;
                    prod[a + b] = prod[a + b].add(coeffs_out[a].mul(rhs[b]));
                }
            }
            trim(prod);
            coeffs_out = std::move(prod);
        }
        return true;
    }
    if (nm == smtlib::DIVIDE) {
        if (!parse_univariate_poly_rec(ps[0], var_out, coeffs_out, depth + 1)) return false;
        for (size_t i = 1; i < ps.size(); ++i) {
            std::vector<Rational> rhs;
            if (!parse_univariate_poly_rec(ps[i], var_out, rhs, depth + 1)) return false;
            trim(rhs);
            if (rhs.size() != 1 || rhs[0].is_zero()) return false;
            for (Rational& c : coeffs_out) c = c.div(rhs[0]);
        }
        return true;
    }
    return false;
}

Term* algebraic_to_helix_term_impl(Theory& th, const lp_algebraic_number_t& a) {
    // Copy a.f before isolating/comparing roots: LibPoly's lp_algebraic_number_cmp may
    // refine `a` in place (replacing and freeing the old a.f), which would dangle a raw alias.
    lp_upolynomial_t* f = lp_upolynomial_construct_copy(a.f);
    const size_t deg = lp_upolynomial_degree(f);
    assert(deg >= 1);

    // Find 1-based root index of `a` among all real roots of `f`.
    std::vector<lp_algebraic_number_t> roots(deg);
    size_t nroots = 0;
    lp_upolynomial_roots_isolate(f, roots.data(), &nroots);
    size_t root_idx_1based = 1;
    for (size_t i = 0; i < nroots; ++i) {
        if (lp_algebraic_number_cmp(&roots[i], &a) == 0) {
            root_idx_1based = i + 1;
        }
        lp_algebraic_number_destruct(&roots[i]);
    }

    // Unpack integer coefficients c_0 + c_1*x + ... + c_d*x^d from the preserved polynomial `f`.
    std::vector<lp_integer_t> coeffs(deg + 1);
    for (size_t i = 0; i <= deg; ++i) lp_integer_construct(&coeffs[i]);
    lp_upolynomial_unpack(f, coeffs.data());
    lp_upolynomial_delete(f);

    Sort* real_sort = th.real_sort();
    Sort* idx_sort = th.int_sort() ? th.int_sort() : real_sort;
    Term* x_var = th.create_term_variable("x", real_sort);
    Sort* r2[2] = {real_sort, real_sort};
    FunctionSymbol* mul_fn = th.get_function(smtlib::MUL, r2);
    FunctionSymbol* add_fn = th.get_function(smtlib::PLUS, r2);

    std::vector<Term*> sum_terms;
    for (size_t d = deg + 1; d-- > 0;) {
        BigInt c = lp_integer_to_bigint(coeffs[d]);
        if (c.is_zero()) continue;
        Term* c_term = th.constant(Rational::value_of(c), real_sort);
        if (d == 0) {
            sum_terms.push_back(c_term);
        } else {
            Term* acc = x_var;
            for (size_t k = 1; k < d; ++k) {
                acc = th.term(mul_fn, acc, x_var);
            }
            if (!c.is_one()) {
                acc = th.term(mul_fn, c_term, acc);
            }
            sum_terms.push_back(acc);
        }
    }
    for (size_t i = 0; i <= deg; ++i) lp_integer_destruct(&coeffs[i]);

    Term* poly_term = nullptr;
    if (sum_terms.empty()) {
        poly_term = th.constant(Rational::zero(), real_sort);
    } else {
        poly_term = sum_terms[0];
        for (size_t i = 1; i < sum_terms.size(); ++i) {
            poly_term = th.term(add_fn, poly_term, sum_terms[i]);
        }
    }

    Sort* ro_args[2] = {real_sort, idx_sort};
    FunctionSymbol* root_obj_fn = th.get_or_create_instantiated_fun(
        "root-obj", {}, ro_args, real_sort,
        FunctionSymbol::INTERNAL | FunctionSymbol::UNINTERPRETEDINTERNAL);
    Term* idx_term = th.numeral(static_cast<int64_t>(root_idx_1based), idx_sort);
    return th.term(root_obj_fn, poly_term, idx_term);
}

} // namespace

bool is_root_obj_term(const Term* t) noexcept {
    if (!t) return false;
    while (t->is_annotated()) t = t->as_annot()->subterm();
    if (!t->is_application()) return false;
    const auto* app = t->as_app();
    FunctionSymbol* fn = app->function();
    return fn->is_uninterpreted_internal() && fn->name() == "root-obj" &&
           app->num_params() == 2 && t->sort()->real_sort()->is_real_sort();
}

bool root_obj_to_mcsat_value(const Term* t, McsatValue& out) {
    if (!is_root_obj_term(t)) return false;
    while (t->is_annotated()) t = t->as_annot()->subterm();
    const auto* app = t->as_app();
    const Term* poly_term = app->param(0);
    const Term* idx_term = app->param(1);
    while (idx_term->is_annotated()) idx_term = idx_term->as_annot()->subterm();
    if (!idx_term->is_constant() || !idx_term->sort()->real_sort()->is_numeric_sort()) return false;
    const Rational idx_r = idx_term->as_const()->rational();
    if (!idx_r.is_integral() || idx_r.numerator() <= BigInt::zero()) return false;
    if (!idx_r.numerator().fits_i64()) return false;
    const size_t idx_1based = static_cast<size_t>(idx_r.numerator().to_i64());

    const TermVariable* var = nullptr;
    std::vector<Rational> qcoeffs;
    if (!parse_univariate_poly_rec(poly_term, var, qcoeffs, 0)) return false;
    while (qcoeffs.size() > 1 && qcoeffs.back().is_zero()) qcoeffs.pop_back();
    if (qcoeffs.size() < 2) return false;
    const size_t deg = qcoeffs.size() - 1;

    BigInt lcm_den(1);
    for (const Rational& c : qcoeffs) {
        const BigInt d = c.denominator();
        if (!d.is_one()) {
            lcm_den = (lcm_den / BigInt::gcd(lcm_den, d)) * d;
        }
    }

    std::vector<lp_integer_t> zcoeffs(deg + 1);
    for (size_t i = 0; i <= deg; ++i) {
        BigInt ci = qcoeffs[i].numerator() * (lcm_den / qcoeffs[i].denominator());
        bigint_to_lp_integer(ci, zcoeffs[i]);
    }
    lp_upolynomial_t* f = lp_upolynomial_construct(lp_Z, deg, zcoeffs.data());
    for (size_t i = 0; i <= deg; ++i) lp_integer_destruct(&zcoeffs[i]);
    if (!f) return false;
    lp_upolynomial_make_primitive_Z(f);

    std::vector<lp_algebraic_number_t> roots(deg);
    size_t nroots = 0;
    lp_upolynomial_roots_isolate(f, roots.data(), &nroots);
    lp_upolynomial_delete(f);

    bool ok = false;
    if (idx_1based >= 1 && idx_1based <= nroots) {
        lp_value_t lv;
        lp_value_construct(&lv, LP_VALUE_ALGEBRAIC, &roots[idx_1based - 1]);
        out = McsatValue::from_lp(lv);
        lp_value_destruct(&lv);
        ok = true;
    }
    for (size_t i = 0; i < nroots; ++i) {
        lp_algebraic_number_destruct(&roots[i]);
    }
    return ok;
}

Term* mcsat_value_to_helix_term(Theory& th, const McsatValue& v, Sort* sort) {
    Sort* rs = sort->real_sort();
    if (rs->is_bool_sort()) {
        return v.bool_value() ? th.true_term() : th.false_term();
    }
    if (rs->is_finite_field_sort()) {
        return th.ff_const(v.is_integer() ? v.to_bigint() : BigInt::zero(), rs->ff_order());
    }
    if (v.is_rational()) {
        return th.constant(v.to_rational(), rs);
    }
    if (v.is_lp() && v.lp_value().type == LP_VALUE_ALGEBRAIC) {
        return algebraic_to_helix_term_impl(th, v.lp_value().value.a);
    }
    return th.constant(Rational::zero(), rs);
}

Term* HelixMcsatBridge::algebraic_to_helix_term(const lp_algebraic_number_t& a) {
    return algebraic_to_helix_term_impl(th_, a);
}

Term* HelixMcsatBridge::mcsat_value_to_helix_term(const McsatValue& v, Sort* sort) {
    return helix::mcsat::mcsat_value_to_helix_term(th_, v, sort);
}

namespace {

template <typename Th, typename S>
Term* try_default_fp_or_rm(Th& th, S* rs) {
    if constexpr (requires(Th& t, S* s) {
                      s->is_fp_sort();
                      t.fp_pos_zero(s->fp_exp_width(), s->fp_sig_width());
                  }) {
        if (rs->is_fp_sort()) return th.fp_pos_zero(rs->fp_exp_width(), rs->fp_sig_width());
    }
    if constexpr (requires(S* s) { s->is_rm_sort(); }) {
        if (rs->is_rm_sort()) {
            if (FunctionSymbol* rne = th.get_function("RNE", {})) return th.term(rne);
        }
    }
    return nullptr;
}

Term* default_term_for_sort_rec(Theory& th, Sort* sort, std::unordered_set<Sort*>& visiting) {
    Sort* rs = sort->real_sort();
    if (rs->is_bool_sort()) return th.false_term();
    if (rs->is_int_sort()) return th.numeral(0, rs);
    if (rs->is_real_sort()) return th.constant(Rational::zero(), rs);
    if (rs->is_bitvec_sort()) return th.bitvec_const(BigInt(0), rs->bitvec_width());
    if (Term* fp_def = try_default_fp_or_rm(th, rs)) return fp_def;
    if (rs->is_finite_field_sort()) return th.ff_const(BigInt(0), rs->ff_order());
    if (rs->is_array_sort()) {
        if (visiting.size() >= 16 || !visiting.insert(rs).second) {
            return th.term(th.get_or_create_model_value("@0", rs));
        }
        Term* elem = default_term_for_sort_rec(th, rs->args()[1], visiting);
        visiting.erase(rs);
        return th.term(th.get_const_array_fun(rs), elem);
    }
    if (rs->is_datatype_sort()) {
        if (visiting.size() >= 16 || !visiting.insert(rs).second) {
            return th.term(th.get_or_create_model_value("@0", rs));
        }
        const auto& ctors = rs->symbol()->dt_constructors();
        for (const auto& dc : ctors) {
            if (dc.selector_sorts.empty()) {
                visiting.erase(rs);
                return th.term(th.get_function_with_result(dc.name, {}, rs, {}));
            }
        }
        for (const auto& dc : ctors) {
            bool hits_cycle = false;
            for (Sort* s : dc.selector_sorts) {
                Sort* ms = s->map_sort(rs->args())->real_sort();
                if (visiting.count(ms)) { hits_cycle = true; break; }
            }
            if (!hits_cycle) {
                std::vector<Term*> args;
                std::vector<Sort*> ss;
                args.reserve(dc.selector_sorts.size());
                ss.reserve(dc.selector_sorts.size());
                for (Sort* s : dc.selector_sorts) {
                    Sort* ms = s->map_sort(rs->args())->real_sort();
                    ss.push_back(ms);
                    args.push_back(default_term_for_sort_rec(th, ms, visiting));
                }
                visiting.erase(rs);
                return th.term(th.get_function_with_result(dc.name, {}, rs, ss), args);
            }
        }
        visiting.erase(rs);
        return th.term(th.get_or_create_model_value("@0", rs));
    }
    return th.term(th.get_or_create_model_value("@0", rs));
}

} // namespace

Term* HelixMcsatBridge::evaluate(Term* t) {
    if (!t) return nullptr;
    Sort* rs = t->sort()->real_sort();
    if (!is_supported_sort(rs)) {
        std::unordered_set<Sort*> visiting;
        return default_term_for_sort_rec(th_, rs, visiting);
    }
    ensure_uf_array_model();
    EvalCache cache;
    cache.use_poly_cmp = model_has_algebraic();
    bool ok = true;
    if (rs->is_bool_sort()) {
        bool b = eval_bool_root(t, cache, ok);
        return b ? th_.true_term() : th_.false_term();
    }
    if (rs->is_int_sort() || rs->is_real_sort()) {
        McsatValue v = eval_arith_root(t, cache, ok);
        return mcsat_value_to_helix_term(v, rs);
    }
    ConcreteVal cv = eval_term_root(t, cache, ok);
    return concrete_val_to_helix_term(cv, rs);
}

bool HelixMcsatBridge::check_assertions(std::span<Term* const> assertions, std::string& out_error) {
    ensure_uf_array_model();
    EvalCache cache;
    cache.use_poly_cmp = model_has_algebraic();
    for (size_t i = 0; i < assertions.size(); ++i) {
        bool ok = true;
        bool val = eval_bool_root(assertions[i], cache, ok);
        if (!ok || !val) {
            out_error = "MCSAT model check failed on assertion #" + std::to_string(i) + ": " +
                        print_term::format_term(assertions[i], false);
            return false;
        }
    }
    return true;
}

std::string HelixMcsatBridge::format_model() {
    ensure_uf_array_model();
    std::ostringstream os;
    os << "(\n";
    for (FunctionSymbol* fn : th_.all_declared_funs_order()) {
        if (!fn->is_uninterpreted() || fn->is_defined() ||
            fn->is_constructor() || fn->is_selector() || fn->is_tester()) continue;
        if (fn->num_params() == 0) {
            Term* ft = th_.term(fn);
            Term* val = evaluate(ft);
            if (val) {
                os << "  (define-fun " << print_term::quote_identifier(fn->name()) << " () "
                   << fn->return_sort()->to_string() << " "
                   << print_term::format_term(val, false) << ")\n";
            }
        } else {
            Sort* ret_rs = fn->return_sort()->real_sort();
            const auto param_sorts = fn->param_sorts();
            os << "  (define-fun " << print_term::quote_identifier(fn->name()) << " (";
            for (size_t i = 0; i < param_sorts.size(); ++i) {
                if (i > 0) os << " ";
                os << "(x!" << i << " " << param_sorts[i]->to_string() << ")";
            }
            os << ") " << fn->return_sort()->to_string() << " ";

            std::string body = print_term::format_term(
                concrete_val_to_helix_term(default_concrete_val(ret_rs), ret_rs), false);
            if (auto ufit = uf_models_.find(fn); ufit != uf_models_.end() && !ufit->second.empty()) {
                const auto& entries = ufit->second;
                for (size_t ei = entries.size(); ei-- > 0;) {
                    const auto& e = entries[ei];
                    std::string cond;
                    if (param_sorts.size() == 1) {
                        std::string v_s = print_term::format_term(
                            concrete_val_to_helix_term(e.args[0], param_sorts[0]), false);
                        cond = "(= x!0 " + v_s + ")";
                    } else {
                        cond = "(and";
                        for (size_t i = 0; i < param_sorts.size(); ++i) {
                            std::string v_s = print_term::format_term(
                                concrete_val_to_helix_term(e.args[i], param_sorts[i]), false);
                            cond += " (= x!" + std::to_string(i) + " " + v_s + ")";
                        }
                        cond += ")";
                    }
                    std::string r_s = print_term::format_term(
                        concrete_val_to_helix_term(e.result, ret_rs), false);
                    body = "(ite " + cond + " " + r_s + " " + body + ")";
                }
            }
            os << body << ")\n";
        }
    }
    os << ")";
    return os.str();
}

std::vector<ModelBuilder::FuncInterpData> HelixMcsatBridge::get_model_func_interps() {
    ensure_uf_array_model();
    std::vector<ModelBuilder::FuncInterpData> out;
    for (FunctionSymbol* fn : th_.all_declared_funs_order()) {
        if (!fn->is_uninterpreted() || fn->is_defined() || fn->num_params() == 0 ||
            fn->is_constructor() || fn->is_selector() || fn->is_tester()) {
            continue;
        }
        ModelBuilder::FuncInterpData fd;
        fd.fun = fn;
        Sort* ret_rs = fn->return_sort()->real_sort();
        const auto param_sorts = fn->param_sorts();
        fd.else_val = concrete_val_to_helix_term(default_concrete_val(ret_rs), ret_rs);
        if (auto ufit = uf_models_.find(fn); ufit != uf_models_.end()) {
            fd.entries.reserve(ufit->second.size());
            for (const auto& e : ufit->second) {
                if (e.args.size() != param_sorts.size()) continue;
                std::vector<Term*> hargs;
                hargs.reserve(param_sorts.size());
                for (size_t i = 0; i < param_sorts.size(); ++i) {
                    hargs.push_back(concrete_val_to_helix_term(e.args[i], param_sorts[i]));
                }
                Term* hret = concrete_val_to_helix_term(e.result, ret_rs);
                fd.entries.push_back(ModelBuilder::FunEntry{std::move(hargs), hret});
            }
        }
        out.push_back(std::move(fd));
    }
    return out;
}

std::vector<std::pair<Sort*, std::vector<Term*>>> HelixMcsatBridge::get_model_sort_universes() {
    ensure_uf_array_model();
    std::vector<std::pair<Sort*, std::vector<Term*>>> out;
    std::vector<Sort*> sorts;
    std::unordered_set<Sort*> sort_set;
    for (const auto& e : th_.declared_sorts()) {
        SortSymbol* ss = e.value;
        if (!ss || ss->is_internal() || ss->is_datatype() || ss->num_params() != 0) continue;
        Sort* s = th_.get_sort(ss, {}, {})->real_sort();
        if (sort_set.insert(s).second) sorts.push_back(s);
    }
    if (sorts.empty()) return out;

    std::unordered_map<Sort*, std::unordered_set<Term*>> seen;
    std::unordered_map<Sort*, std::vector<Term*>> vals;
    auto add_val = [&](Term* t) {
        if (!t) return;
        Sort* rs = t->sort()->real_sort();
        if (sort_set.count(rs) && seen[rs].insert(t).second) {
            vals[rs].push_back(t);
        }
    };
    for (FunctionSymbol* fn : th_.all_declared_funs_order()) {
        if (!fn->is_uninterpreted() || fn->is_defined() || fn->num_params() != 0) continue;
        Sort* rs = fn->return_sort()->real_sort();
        if (sort_set.count(rs)) add_val(evaluate(th_.term(fn)));
    }
    for (const auto& [fn, tbl] : uf_models_) {
        const auto ps = fn->param_sorts();
        Sort* ret_rs = fn->return_sort()->real_sort();
        for (const auto& e : tbl) {
            for (size_t i = 0; i < ps.size() && i < e.args.size(); ++i) {
                if (sort_set.count(ps[i]->real_sort())) {
                    add_val(concrete_val_to_helix_term(e.args[i], ps[i]));
                }
            }
            if (sort_set.count(ret_rs)) {
                add_val(concrete_val_to_helix_term(e.result, ret_rs));
            }
        }
    }
    for (Sort* s : sorts) {
        auto& u = vals[s];
        if (u.empty()) u.push_back(concrete_val_to_helix_term(default_concrete_val(s), s));
        std::sort(u.begin(), u.end(), [](Term* a, Term* b) {
            return a->to_string() < b->to_string();
        });
        out.emplace_back(s, std::move(u));
    }
    return out;
}

std::vector<ModelBuilder::DivZeroEntry> HelixMcsatBridge::get_model_div_zero_interps() {
    ensure_uf_array_model();
    std::vector<ModelBuilder::DivZeroEntry> out;
    auto push_unique = [&](const std::string& op, const Rational& dividend, Term* val) {
        if (!val) return;
        for (const auto& e : out) {
            if (e.op == op && e.dividend == dividend) return;
        }
        out.push_back(ModelBuilder::DivZeroEntry{op, dividend, val});
    };

    for (const auto& entry : rdiv_entries_) {
        if (entry.q_var == kNullTerm) continue;
        McsatValue qv;
        if (!solver_.get_value(entry.q_var, qv) || !qv.is_lp()) continue;
        McsatValue eb = eval_rp_in_model(entry.b);
        if (!eb.is_lp() || lp_value_sgn(&eb.lp_value()) != 0) continue;
        McsatValue ea = eval_rp_in_model(entry.a);
        if (!ea.is_rational()) continue;
        push_unique(std::string(smtlib::DIVIDE), ea.to_rational(),
                    mcsat_value_to_helix_term(qv, th_.real_sort()));
    }

    for (const auto& entry : idiv_entries_) {
        McsatValue eb = eval_rp_in_model(entry.b);
        if (!eb.is_integer() || !eb.to_bigint().is_zero()) continue;
        McsatValue ea = eval_rp_in_model(entry.a);
        if (!ea.is_integer()) continue;
        Rational div_r = Rational::value_of(ea.to_bigint(), BigInt(1));
        if (entry.q_var != kNullTerm) {
            McsatValue qv;
            if (solver_.get_value(entry.q_var, qv) && qv.is_lp()) {
                push_unique(std::string(smtlib::DIV), div_r,
                            mcsat_value_to_helix_term(qv, th_.int_sort()));
            }
        }
        if (entry.r_var != kNullTerm) {
            McsatValue rv;
            if (solver_.get_value(entry.r_var, rv) && rv.is_lp()) {
                push_unique(std::string(smtlib::MOD), div_r,
                            mcsat_value_to_helix_term(rv, th_.int_sort()));
            }
        }
    }

    return out;
}

} // namespace helix::mcsat
