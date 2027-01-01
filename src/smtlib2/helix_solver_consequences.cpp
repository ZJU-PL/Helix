#include "smtlib2/helix_solver.hpp"

#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"

#include <algorithm>
#include <cstdint>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace helix {

namespace {

// Check whether `t` is a 0-ary user-declared uninterpreted constant (not a constructor/selector/tester/model value).
bool is_uninterp_const_term(Term* t) {
    t = strip_annotations(t);
    if (!t || !t->is_application()) return false;
    auto* app = t->as_app();
    if (app->num_params() != 0) return false;
    FunctionSymbol* fn = app->function();
    return fn->is_uninterpreted() && !fn->is_defined() &&
           !fn->is_constructor() && !fn->is_selector() &&
           !fn->is_tester() && !fn->is_model_value();
}

// Extract exact Rational value from a ground numeric value term (ConstantTerm, (- c), (/ a b)).
std::optional<Rational> extract_ground_rational(Term* t, int depth = 0) {
    if (!t || depth > 16) return std::nullopt;
    t = strip_annotations(t);
    if (t->is_constant()) {
        auto* ct = t->as_const();
        if (ct->is_numeral() || ct->is_decimal() ||
            ct->const_kind() == ConstantKind::RationalVal) {
            return ct->rational();
        }
        return std::nullopt;
    }
    if (!t->is_application()) return std::nullopt;
    auto* app = t->as_app();
    const std::string_view nm = app->function()->name();
    if (nm == smtlib::MINUS && app->num_params() == 1) {
        if (auto r = extract_ground_rational(app->param(0), depth + 1)) {
            return r->negate();
        }
        return std::nullopt;
    }
    if (nm == smtlib::DIVIDE && app->num_params() == 2) {
        auto r0 = extract_ground_rational(app->param(0), depth + 1);
        auto r1 = extract_ground_rational(app->param(1), depth + 1);
        if (r0 && r1 && !r1->is_zero()) {
            return r0->div(*r1);
        }
        return std::nullopt;
    }
    return std::nullopt;
}

bool values_semantically_equal(Term* a, Term* b) {
    a = strip_annotations(a);
    b = strip_annotations(b);
    if (a == b) return true;
    if (!a || !b) return false;
    auto ra = extract_ground_rational(a);
    auto rb = extract_ground_rational(b);
    if (ra.has_value() && rb.has_value()) {
        return *ra == *rb;
    }
    if (a->is_application() && b->is_application()) {
        auto* aa = a->as_app();
        auto* ba = b->as_app();
        if (aa->function() != ba->function() || aa->num_params() != ba->num_params()) return false;
        for (size_t i = 0; i < aa->num_params(); ++i) {
            if (!values_semantically_equal(aa->param(i), ba->param(i))) return false;
        }
        return true;
    }
    return false;
}

// Check whether `t` is a genuine concrete theory value (matching Z3's `ast_manager::is_value`).
// Explicitly rejects abstract uninterpreted-sort model values (`@val!k`).
bool is_ground_value_term(Theory& th, Term* t, int depth = 0) {
    if (!t || depth > 32) return false;
    t = strip_annotations(t);
    if (t == th.true_term() || t == th.false_term()) return true;
    if (t->is_constant()) return true;
    if (!t->is_application()) return false;
    auto* app = t->as_app();
    FunctionSymbol* fn = app->function();
    if (fn->is_model_value()) return false;
    const std::string_view nm = fn->name();
    // Unary minus of a numeric literal: `(- 5)` or `(- 1.5)`
    if (nm == smtlib::MINUS && app->num_params() == 1) {
        Term* arg = strip_annotations(app->param(0));
        return arg && arg->is_constant() &&
               (arg->as_const()->is_numeral() || arg->as_const()->is_decimal() ||
                arg->as_const()->const_kind() == ConstantKind::RationalVal);
    }
    // Rational fraction `(/ a b)` of numeric literals
    if (nm == smtlib::DIVIDE && app->num_params() == 2) {
        return is_ground_value_term(th, app->param(0), depth + 1) &&
               is_ground_value_term(th, app->param(1), depth + 1);
    }
    // Datatype constructor applied to ground values (includes 0-ary enum constants like `Red`)
    if (fn->is_constructor()) {
        for (Term* p : app->parameters()) {
            if (!is_ground_value_term(th, p, depth + 1)) return false;
        }
        return true;
    }
    return false;
}

Term* build_consequence_formula(Theory& th,
                                const std::vector<Term*>& orig_assumps,
                                const std::vector<uint32_t>& ant_indices,
                                Term* orig_var,
                                Term* ref_val,
                                bool is_bool) {
    Term* ant = th.true_term();
    if (ant_indices.size() == 1) {
        ant = orig_assumps[ant_indices[0]];
    } else if (ant_indices.size() > 1) {
        std::vector<Term*> prems;
        prems.reserve(ant_indices.size());
        for (uint32_t idx : ant_indices) {
            if (idx < orig_assumps.size()) prems.push_back(orig_assumps[idx]);
        }
        if (prems.empty()) ant = th.true_term();
        else if (prems.size() == 1) ant = prems[0];
        else ant = th.mk_and(prems);
    }
    Term* rhs = nullptr;
    if (is_bool) {
        rhs = (ref_val == th.true_term()) ? orig_var : th.mk_not(orig_var);
    } else {
        rhs = th.mk_eq(orig_var, ref_val);
    }
    return th.mk_implies(ant, rhs);
}

Term* build_lit_for_var(Theory& th, Term* var, Term* ref_val) {
    if (var->sort()->real_sort()->is_bool_sort()) {
        return (ref_val == th.true_term()) ? var : th.mk_not(var);
    }
    return th.mk_eq(var, ref_val);
}

} // namespace

LBool HelixSolver::get_consequences(std::span<Term* const> assumptions,
                                    std::span<Term* const> variables,
                                    std::vector<Term*>& out_consequences) {
    out_consequences.clear();

    // 1. Validate all assumptions are Boolean (matching Z3 context::get_consequences).
    bool has_false_assump = false;
    std::vector<Term*> dedup_assumps;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_assumps;
    for (Term* raw_a : assumptions) {
        Term* a = strip_annotations(raw_a);
        if (!a || !a->sort()->real_sort()->is_bool_sort()) {
            throw SMTLIBException("get-consequences: assumption must have Bool sort");
        }
        if (a == theory_.true_term()) continue;
        if (a == theory_.false_term()) {
            has_false_assump = true;
            continue;
        }
        if (seen_assumps.insert(a).second) {
            dedup_assumps.push_back(a);
        }
    }

    if (has_false_assump) {
        last_result_ = LBool::UNSAT;
        return record_check_sat_result(LBool::UNSAT);
    }

    std::vector<Term*> dedup_vars;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_vars;
    for (Term* raw_v : variables) {
        Term* v = strip_annotations(raw_v);
        if (!v) throw SMTLIBException("get-consequences: null variable term");
        if (seen_vars.insert(v).second) {
            dedup_vars.push_back(v);
        }
    }

    // Scoped push/pop guard so fresh auxiliary constants & temporary clauses never leak.
    struct ScopedPush {
        HelixSolver& s;
        bool active = false;
        void ensure() {
            if (!active) {
                s.push(1);
                active = true;
            }
        }
        ~ScopedPush() {
            if (active) {
                s.pop(1);
            }
        }
    } scope{*this};

    // Always push a clean scope when variables are present so temporary diseq atoms/clauses
    // added during consequence finding are cleanly popped afterwards.
    if (!dedup_vars.empty() || !dedup_assumps.empty()) {
        scope.ensure();
    }

    // Z3's get-consequences does not require callers to enable :produce-models beforehand.
    const bool prev_models_opt = options_.produce_models();
    if (!prev_models_opt) options_.set(":produce-models", true);
    struct RestoreModelsOpt {
        OptionMap& opts;
        bool prev;
        ~RestoreModelsOpt() {
            if (!prev) opts.set(":produce-models", false);
        }
    } models_guard{options_, prev_models_opt};

    // 2. Normalize non-uninterp-const variables & assumptions (Z3 smt_consequences.cpp lines 313-342).
    static uint64_t fresh_seq = 0;
    auto mk_fresh_const = [&](const char* prefix, Sort* sort) -> Term* {
        std::string nm;
        do {
            nm = std::string("@csq_") + prefix + "_" + std::to_string(++fresh_seq);
        } while (theory_.lookup_declared_fun(nm) != nullptr);
        FunctionSymbol* fs = theory_.declare_fun(nm, {}, sort);
        return theory_.term(fs);
    };

    std::vector<Term*> norm_vars;
    std::vector<Term*> var_orig;
    norm_vars.reserve(dedup_vars.size());
    var_orig.reserve(dedup_vars.size());
    for (Term* v : dedup_vars) {
        if (is_uninterp_const_term(v)) {
            norm_vars.push_back(v);
            var_orig.push_back(v);
        } else {
            scope.ensure();
            Term* fc = mk_fresh_const("v", v->sort());
            assert_term(theory_.mk_eq(fc, v));
            norm_vars.push_back(fc);
            var_orig.push_back(v);
        }
    }

    std::vector<Term*> norm_assumps;
    std::vector<Term*> assump_orig;
    norm_assumps.reserve(dedup_assumps.size());
    assump_orig.reserve(dedup_assumps.size());
    for (Term* a : dedup_assumps) {
        if (is_uninterp_const_term(a)) {
            norm_assumps.push_back(a);
            assump_orig.push_back(a);
        } else {
            scope.ensure();
            Term* fc = mk_fresh_const("a", theory_.bool_sort());
            assert_term(theory_.mk_eq(fc, a));
            norm_assumps.push_back(fc);
            assump_orig.push_back(a);
        }
    }

    // 3. Initial satisfiability check under assumptions.
    const LBool init_res = check_sat_assuming(norm_assumps);
    if (init_res != LBool::SAT) {
        if (scope.active) {
            scope.active = false;
            pop(1);
        }
        last_result_ = init_res;
        return record_check_sat_result(init_res);
    }

    // Match Z3: quantified formulas are unsupported for consequence finding.
    if (engine_->has_quantifiers() || (quant_ && quant_->has_active_quantifiers())) {
        if (scope.active) {
            scope.active = false;
            pop(1);
        }
        last_result_ = LBool::UNKNOWN;
        reason_unknown_ = ReasonUnknown::INCOMPLETE;
        return record_check_sat_result(LBool::UNKNOWN);
    }

    if (norm_vars.empty()) {
        if (scope.active) {
            scope.active = false;
            pop(1);
        }
        last_result_ = LBool::SAT;
        return record_check_sat_result(LBool::SAT);
    }

    // 4. Evaluate variables in reference model to build candidate map `m_var2val`.
    auto init_vals = get_value(norm_vars);

    // 5a. White-box Core CDCL(T) path (Z3 smt_consequences.cpp equivalent!).
    const bool can_use_whitebox =
        backend_.is_model(ActiveModelBackend::Core) &&
        engine_ && !engine_->is_unsat() &&
        !options_.proof_check_mode() &&
        !core_preproc_applied_ &&
        core_elim_defs_.empty() &&
        core_unc_model_steps_.empty() &&
        (!linar_ || !linar_->nl_has_constraints());

    if (can_use_whitebox) {
        std::vector<DPLLEngine::ConsequenceCandidate> cands;
        cands.reserve(norm_vars.size());
        for (size_t i = 0; i < norm_vars.size(); ++i) {
            Term* val = init_vals[i].value;
            if (!is_ground_value_term(theory_, val)) continue;

            DPLLEngine::ConsequenceCandidate cc;
            cc.canon_var = norm_vars[i];
            cc.orig_var = var_orig[i];
            cc.ref_val = val;
            cc.is_bool = norm_vars[i]->sort()->real_sort()->is_bool_sort();
            if (cc.is_bool) {
                Literal bl = clausifier_->to_literal(norm_vars[i]);
                if (bl.is_null()) continue;
                cc.bool_lit = bl;
                // diseq_lit asserts (var != ref_val): neg(bl) if ref_val==true, pos(bl) if ref_val==false.
                cc.diseq_lit = (val == theory_.true_term()) ? bl.negate() : bl;
            }
            cands.push_back(std::move(cc));
        }

        DPLLEngine::ConsequenceCallbacks cbs;
        cbs.mk_diseq_lit = [&](Term* var, Term* val, bool& out_always_true) -> Literal {
            out_always_true = false;
            Term* eq = theory_.mk_eq(var, val);
            if (eq == theory_.true_term()) {
                out_always_true = true;
                return Literal();
            }
            if (eq == theory_.false_term()) {
                return Literal();
            }
            Literal el = clausifier_->to_literal(eq);
            if (el.is_null()) return Literal();
            return el.negate();
        };

        cbs.cc_check_and_explain_eq = [&](Term* var, Term* val, std::vector<Literal>& out_reasons) -> bool {
            if (!cc_) return false;
            CCTerm* cv = cc_->get_cc_term(var);
            if (!cv) return false;
            CCTerm* cval = cc_->get_cc_term(val);
            if (!cval) {
                if (auto r = extract_ground_rational(val)) {
                    cval = cc_->get_cc_term(theory_.constant(*r, val->sort()->real_sort()));
                }
            }
            if (!cval || cv->rep() != cval->rep()) return false;
            cc_->explain_eq(cv, cval, out_reasons);
            return true;
        };

        cbs.cc_is_definitely_diseq = [&](Term* var, Term* val) -> bool {
            if (!cc_) return false;
            CCTerm* cv = cc_->get_cc_term(var);
            if (!cv) return false;
            CCTerm* rep = cv->rep();
            if (!rep || !rep->flat_term()) return false;
            Term* rt = rep->flat_term();
            if (is_ground_value_term(theory_, rt) && !values_semantically_equal(rt, val)) {
                return true;
            }
            return false;
        };

        cbs.prune_unfixed_via_model = [&](std::span<const std::pair<Term*, Term*>> pairs,
                                          std::vector<uint8_t>& out_changed) {
            out_changed.assign(pairs.size(), 0u);
            if (pairs.empty()) return;
            model_valid_ = false;
            ensure_model_built();
            for (size_t i = 0; i < pairs.size(); ++i) {
                Term* ev = model_->evaluate(pairs[i].first);
                if (ev && is_ground_value_term(theory_, ev) &&
                    !values_semantically_equal(ev, pairs[i].second)) {
                    out_changed[i] = 1u;
                }
            }
        };

        cbs.values_equal = [](Term* a, Term* b) -> bool {
            return values_semantically_equal(a, b);
        };

        std::vector<DPLLEngine::FixedConsequence> fixed;
        auto status = engine_->run_consequences(cands, cbs, fixed, /*chunk_size=*/100u);

        if (status == DPLLEngine::ConsequenceStatus::Done) {
            out_consequences.reserve(fixed.size());
            for (const auto& fc : fixed) {
                out_consequences.push_back(build_consequence_formula(
                    theory_, assump_orig, fc.assump_indices, fc.orig_var, fc.ref_val, fc.is_bool));
            }
            if (scope.active) {
                scope.active = false;
                pop(1);
            }
            last_result_ = LBool::SAT;
            return record_check_sat_result(LBool::SAT);
        }

        // If aborted by timeout/cancel/rlimit, propagate UNKNOWN immediately.
        if (engine_->is_termination_requested()) {
            if (scope.active) {
                scope.active = false;
                pop(1);
            }
            last_result_ = LBool::UNKNOWN;
            reason_unknown_ = ReasonUnknown::TIMEOUT;
            return record_check_sat_result(LBool::UNKNOWN);
        }
        // Otherwise fall through to chunked black-box fallback (e.g. theory returned incomplete).
    }

    // 5a-DL. White-box DiffLogic CDCL(T) path (internal DPLLEngine + incremental FW matrix).
    if (backend_.is_model(ActiveModelBackend::DiffLogic) && dl_solver_ &&
        !options_.proof_check_mode()) {
        std::vector<Term*> dl_canon;
        std::vector<Term*> dl_orig;
        std::vector<Term*> dl_vals;
        dl_canon.reserve(norm_vars.size());
        dl_orig.reserve(norm_vars.size());
        dl_vals.reserve(norm_vars.size());
        for (size_t i = 0; i < norm_vars.size(); ++i) {
            Term* val = init_vals[i].value;
            if (!is_ground_value_term(theory_, val)) continue;
            dl_canon.push_back(norm_vars[i]);
            dl_orig.push_back(var_orig[i]);
            dl_vals.push_back(val);
        }
        std::vector<dl::DlConsequence> dl_fixed;
        auto dl_status = dl_solver_->run_consequences(
            dl_canon, dl_orig, dl_vals, dl_fixed, /*chunk_size=*/100u);
        if (dl_status == dl::DlConsequenceStatus::Done) {
            out_consequences.reserve(dl_fixed.size());
            for (const auto& fc : dl_fixed) {
                out_consequences.push_back(build_consequence_formula(
                    theory_, assump_orig, fc.assump_indices, fc.orig_var, fc.ref_val, fc.is_bool));
            }
            if (scope.active) {
                scope.active = false;
                pop(1);
            }
            last_result_ = LBool::SAT;
            return record_check_sat_result(LBool::SAT);
        }
        if (dl_status == dl::DlConsequenceStatus::Aborted) {
            if (scope.active) {
                scope.active = false;
                pop(1);
            }
            last_result_ = LBool::UNKNOWN;
            reason_unknown_ = unknown_reason_from_timeout();
            return record_check_sat_result(LBool::UNKNOWN);
        }
        // DlConsequenceStatus::Unsupported (e.g. FW overflow or empty-assertions fast SAT):
        // fall through cleanly to 5b chunked black-box fallback.
    }

    // 5b. Chunked black-box backbone fallback (for FastBv, MCSAT, NiaBv, Opt, or fallback).
    const bool prev_ua_opt = options_.produce_unsat_assumptions();
    if (!prev_ua_opt) options_.set(":produce-unsat-assumptions", true);
    struct RestoreUaOpt {
        OptionMap& opts;
        bool prev;
        ~RestoreUaOpt() {
            if (!prev) opts.set(":produce-unsat-assumptions", false);
        }
    } ua_guard{options_, prev_ua_opt};

    std::unordered_map<Term*, uint32_t, TermPtrHash, TermPtrEq> norm_assump_to_idx;
    for (uint32_t i = 0; i < norm_assumps.size(); ++i) {
        norm_assump_to_idx.emplace(norm_assumps[i], i);
    }

    struct BbCand {
        Term* canon_var;
        Term* orig_var;
        Term* ref_val;
        Term* eq_lit;
        bool is_bool;
    };
    std::vector<BbCand> active_cands;
    active_cands.reserve(norm_vars.size());
    for (size_t i = 0; i < norm_vars.size(); ++i) {
        Term* val = init_vals[i].value;
        if (!is_ground_value_term(theory_, val)) continue;
        active_cands.push_back(BbCand{
            norm_vars[i],
            var_orig[i],
            val,
            build_lit_for_var(theory_, norm_vars[i], val),
            norm_vars[i]->sort()->real_sort()->is_bool_sort()
        });
    }

    constexpr size_t kBbChunkSize = 64u;
    bool hit_unknown = false;
    while (!active_cands.empty()) {
        const size_t take = std::min(kBbChunkSize, active_cands.size());
        std::vector<Term*> neg_disj;
        neg_disj.reserve(take);
        for (size_t i = 0; i < take; ++i) {
            neg_disj.push_back(theory_.mk_not(active_cands[i].eq_lit));
        }
        Term* block = (neg_disj.size() == 1) ? neg_disj[0] : theory_.mk_or(neg_disj);

        push(1);
        assert_term(block);
        const LBool cr = check_sat_assuming(norm_assumps);
        if (cr == LBool::SAT) {
            // Prune ALL remaining candidates whose value changed in this SAT model!
            std::vector<Term*> eval_terms;
            eval_terms.reserve(active_cands.size());
            for (const auto& c : active_cands) eval_terms.push_back(c.canon_var);
            auto new_vals = get_value(eval_terms);
            pop(1);

            std::vector<BbCand> next_active;
            next_active.reserve(active_cands.size());
            for (size_t i = 0; i < active_cands.size(); ++i) {
                Term* nv = new_vals[i].value;
                if (nv && is_ground_value_term(theory_, nv) &&
                    !values_semantically_equal(nv, active_cands[i].ref_val)) {
                    continue; // Proven unfixed!
                }
                next_active.push_back(active_cands[i]);
            }
            if (next_active.size() == active_cands.size()) {
                hit_unknown = true;
                break;
            }
            active_cands = std::move(next_active);
        } else if (cr == LBool::UNSAT) {
            // Every candidate in this chunk is guaranteed fixed under norm_assumps!
            std::vector<Term*> chunk_ua = get_unsat_assumptions();
            pop(1);
            for (size_t i = 0; i < take; ++i) {
                const BbCand& c = active_cands[i];
                std::vector<uint32_t> ant_idxs;
                if (!norm_assumps.empty() && !chunk_ua.empty()) {
                    push(1);
                    assert_term(theory_.mk_not(c.eq_lit));
                    LBool pr = check_sat_assuming(norm_assumps);
                    if (pr == LBool::UNSAT) {
                        for (Term* u : get_unsat_assumptions()) {
                            if (auto it = norm_assump_to_idx.find(u); it != norm_assump_to_idx.end()) {
                                ant_idxs.push_back(it->second);
                            }
                        }
                        std::sort(ant_idxs.begin(), ant_idxs.end());
                        ant_idxs.erase(std::unique(ant_idxs.begin(), ant_idxs.end()), ant_idxs.end());
                    } else {
                        // Conservative fallback: use all assumptions from chunk core.
                        for (Term* u : chunk_ua) {
                            if (auto it = norm_assump_to_idx.find(u); it != norm_assump_to_idx.end()) {
                                ant_idxs.push_back(it->second);
                            }
                        }
                        std::sort(ant_idxs.begin(), ant_idxs.end());
                        ant_idxs.erase(std::unique(ant_idxs.begin(), ant_idxs.end()), ant_idxs.end());
                    }
                    pop(1);
                }
                out_consequences.push_back(build_consequence_formula(
                    theory_, assump_orig, ant_idxs, c.orig_var, c.ref_val, c.is_bool));
            }
            active_cands.erase(active_cands.begin(), active_cands.begin() + static_cast<ptrdiff_t>(take));
        } else {
            pop(1);
            hit_unknown = true;
            break;
        }
    }

    if (scope.active) {
        scope.active = false;
        pop(1);
    }
    const LBool final_res = hit_unknown ? LBool::UNKNOWN : LBool::SAT;
    last_result_ = final_res;
    return record_check_sat_result(final_res);
}

std::optional<bool> HelixSolver::generate_cubes(std::span<Term* const> vars,
                                                uint32_t cutoff,
                                                std::vector<std::vector<Term*>>& out_cubes,
                                                std::vector<Term*>* out_split_vars) {
    out_cubes.clear();
    if (out_split_vars) out_split_vars->clear();
    ensure_logic();

    // Non-Core logics (BV, FP, HORN) delegate to caller's fallback.
    if (bv_deferred_ || chc_deferred_ ||
        theory_.logic().is_bit_vector() || theory_.logic().is_floating_point() ||
        theory_.logic().name() == "HORN") {
        return std::nullopt;
    }

    // Flush deferred assertions into Core DPLLEngine without core preprocessing so all
    // user variables and theory atoms remain directly inspectable.
    if (core_deferred_) {
        flush_core_deferred(/*allow_preproc=*/false);
    } else if (core_preproc_applied_) {
        resync_assertions_to_engine(assertions_.size());
    }

    if (!engine_) return std::nullopt;
    if (engine_->is_unsat()) return false;

    // Wrap cubing in a clean push/pop scope so temporary failed-literal learnt clauses
    // and newly internalized candidate atoms never pollute the user's solver state.
    push(1);
    struct PopGuard {
        HelixSolver& s;
        ~PopGuard() { s.pop(1); }
    } pop_guard{*this};

    engine_->clear_assumptions();
    if (!engine_->propagate() || engine_->is_unsat()) {
        return false;
    }

    std::vector<Literal> cand_lits;
    cand_lits.reserve(vars.size());
    for (Term* raw_v : vars) {
        Term* v = strip_annotations(raw_v);
        if (!v || !v->sort()->real_sort()->is_bool_sort()) continue;
        Literal l = clausifier_->to_literal(v);
        if (!l.is_null()) {
            if (l.get_atom()->index_in_engine < 0) engine_->add_atom(l.get_atom());
            cand_lits.push_back(l);
        }
    }

    const uint32_t depth = (cutoff == UINT32_MAX) ? 2u : std::min<uint32_t>(cutoff, 8u);
    std::vector<std::vector<Literal>> raw_cubes;
    if (!engine_->run_lookahead_cubes(cand_lits, depth, /*budget=*/2000u, raw_cubes)) {
        return false;
    }

    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_split;
    out_cubes.reserve(raw_cubes.size());
    for (const auto& rc : raw_cubes) {
        std::vector<Term*> tc;
        tc.reserve(rc.size());
        for (Literal l : rc) {
            Term* atom_t = l.get_atom() ? l.get_atom()->get_smt_formula(theory_) : nullptr;
            if (!atom_t) continue;
            if (out_split_vars && seen_split.insert(atom_t).second) {
                out_split_vars->push_back(atom_t);
            }
            tc.push_back(l.is_negated() ? theory_.mk_not(atom_t) : atom_t);
        }
        out_cubes.push_back(std::move(tc));
    }
    return !out_cubes.empty();
}

} // namespace helix
