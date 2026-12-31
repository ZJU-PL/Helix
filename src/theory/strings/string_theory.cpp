#include "theory/strings/string_theory.hpp"

#include "logic/smtlib_constants.hpp"
#include "theory/strings/bounded_sat_weq.hpp"
#include "theory/strings/extf_solver.hpp"
#include "theory/strings/morphism_solver.hpp"
#include "theory/strings/periodic_rewriter.hpp"
#include "theory/strings/regexp_solver.hpp"
#include "theory/strings/sft_solver.hpp"

namespace helix::strings {

StringTheory::StringTheory(DPLLEngine& engine, CClosure& cc, LinArSolve& linar, Clausifier& clausifier)
    : state_(engine, cc, linar, clausifier),
      base_(state_),
      core_(state_),
      parikh_(state_),
      model_builder_(state_, core_) {
    sat_weq_ = std::make_unique<BoundedSatWeqSolver>(state_);
    regexp_ = std::make_unique<RegExpSolver>(state_);
    extf_ = std::make_unique<ExtfSolver>(state_);
    morphism_ = std::make_unique<MorphismSolver>(state_);
    sft_ = std::make_unique<SftSolver>(state_, *regexp_);
    periodic_ = std::make_unique<PeriodicRewriter>(state_);

    extf_->set_regex_matcher(regex_match_fn());
    model_builder_.set_regex_witness_fn(
        [this](const std::vector<ActiveMembership>& mems,
               std::optional<size_t> exact_len,
               const std::unordered_set<UString, UStringHash>& forbidden) -> std::optional<UString> {
            return regexp_ ? regexp_->synthesize_witness(mems, exact_len, forbidden) : std::nullopt;
        });
}

StringTheory::~StringTheory() = default;

void StringTheory::register_term(Term* t, CCTerm* cc_term) {
    state_.register_term(t, cc_term);
}

void StringTheory::register_predicate(Literal pos_lit, CCAppTerm* cc_app, ApplicationTerm* term) {
    state_.register_predicate(pos_lit, cc_app, term);
}

void StringTheory::build_model(std::unordered_map<CCTerm*, Term*>& class_vals) {
    model_builder_.build_model(class_vals);
}

RegexMatchFn StringTheory::regex_match_fn() const {
    return [this](const UString& s, Term* r) -> std::optional<bool> {
        return regexp_ ? regexp_->derive().matches(s, r) : std::nullopt;
    };
}

std::optional<bool> StringTheory::check_regex_equiv(Term* r1, Term* r2) const {
    if (!regexp_) return std::nullopt;
    return regexp_->derive().check_equiv(r1, r2);
}

Clause* StringTheory::start_check() {
    state_.reset_check_sat_counters();
    parikh_.reset_check_sat_counters();
    if (sft_) sft_->reset_check_sat_counters();
    if (sat_weq_) sat_weq_->reset_check_sat_counters();
    reset_fmf_state();
    return nullptr;
}

void StringTheory::end_check() {}

Literal StringTheory::select_polarity(Literal lit) {
    if (lit.is_null()) return lit;
    DPLLAtom* a = lit.get_atom();
    if (!a) return lit;

    // Prefer empty strings (`x = ""`) and variable/length equalities (`len(x) = len(y)`, `x = y`)
    // before branching into non-empty / Nielsen splits (cvc5 empty-first heuristic).
    if (a->kind() == AtomKind::CCEquality) {
        auto* eq = static_cast<CCEquality*>(a);
        CCTerm* l = eq->lhs();
        CCTerm* r = eq->rhs();
        if (l && r) {
            Sort* ls = l->sort()->real_sort();
            if (ls->is_string_sort()) {
                Term* lf = l->flat_term();
                Term* rf = r->flat_term();
                if (StringState::is_empty_string_const(lf) || StringState::is_empty_string_const(rf)) {
                    return a->get_pos_lit();
                }
                auto is_concat_cc = [](CCTerm* ct) noexcept {
                    return ct->is_app() && !ct->as_app()->func()->is_uninterpreted() &&
                           ct->as_app()->func()->name() == smtlib::STR_CONCAT;
                };
                auto has_const_in_concat = [&](auto&& self, CCTerm* ct, int depth) noexcept -> bool {
                    if (!ct || depth > 4 || !is_concat_cc(ct)) return false;
                    for (CCTerm* arg : ct->as_app()->args()) {
                        if (!arg) continue;
                        if (StringState::is_string_const(arg->flat_term())) return true;
                        if (self(self, arg, depth + 1)) return true;
                    }
                    return false;
                };
                auto has_skolem_prefix = [&](CCTerm* ct, std::string_view pfx) noexcept {
                    if (!is_concat_cc(ct)) return false;
                    for (CCTerm* arg : ct->as_app()->args()) {
                        if (arg && arg->flat_term() && arg->flat_term()->is_application()) {
                            if (arg->flat_term()->as_app()->function()->name().starts_with(pfx)) return true;
                        }
                    }
                    return false;
                };
                if (!StringState::is_string_const(lf) && !StringState::is_string_const(rf)) {
                    const bool const_cat = has_const_in_concat(has_const_in_concat, l, 0) ||
                                           has_const_in_concat(has_const_in_concat, r, 0);
                    const bool is_csplit = has_skolem_prefix(l, "@str_sk_csplit") ||
                                           has_skolem_prefix(r, "@str_sk_csplit");
                    const bool is_vsplit = has_skolem_prefix(l, "@str_sk_vsplit") ||
                                           has_skolem_prefix(r, "@str_sk_vsplit");
                    const bool is_rp_cat = has_skolem_prefix(l, "@str_sk_rp") ||
                                           has_skolem_prefix(r, "@str_sk_rp");
                    const bool is_rpa = has_skolem_prefix(l, "@str_sk_rpa") ||
                                        has_skolem_prefix(r, "@str_sk_rpa") ||
                                        has_skolem_prefix(l, "@str_sk_rprea") ||
                                        has_skolem_prefix(r, "@str_sk_rprea");
                    const bool respect_phase = const_cat || is_csplit || is_vsplit || is_rp_cat;
                    if (!respect_phase || (!a->has_saved_phase && !is_csplit && !is_rpa)) {
                        return a->get_pos_lit();
                    }
                }
            } else if (ls->is_int_sort()) {
                auto is_len_cc = [](CCTerm* ct) noexcept {
                    return ct->is_app() && !ct->as_app()->func()->is_uninterpreted() &&
                           ct->as_app()->func()->name() == smtlib::STR_LEN;
                };
                if (is_len_cc(l) && is_len_cc(r)) {
                    return a->get_pos_lit();
                }
            }
        }
    } else if (a->kind() == AtomKind::BoundConstraint) {
        auto* bc = static_cast<BoundConstraint*>(a);
        LinVar* v = bc->var();
        if (v && !v->is_slack && v->term && v->term->is_application()) {
            auto* app = v->term->as_app();
            if (!app->function()->is_uninterpreted() &&
                app->function()->name() == smtlib::STR_LEN &&
                bc->bound().real().is_zero() && bc->bound().eps() == 0) {
                // BoundConstraint represents (str.len s) <= 0 => prefer pos (`s = ""`)!
                return a->get_pos_lit();
            }
        }
    } else if (a->kind() == AtomKind::NamedAtom && !a->has_saved_phase) {
        Term* t = static_cast<NamedAtom*>(a)->smt_term();
        if (t && t->is_application()) {
            auto* app = t->as_app();
            if (!app->function()->is_uninterpreted() &&
                app->function()->name() == smtlib::STR_CONTAINS &&
                app->num_params() == 2) {
                // Prefer the terminating no-op base case (~contains) on first try
                // (prevents infinite recursive unfolding of str.replace_all / str.replace).
                return a->get_neg_lit();
            }
        }
    }
    return lit;
}

Clause* StringTheory::set_literal(Literal lit) {
    state_.on_set_literal(lit);
    return nullptr;
}

void StringTheory::backtrack_literal(Literal lit) {
    state_.on_backtrack_literal(lit);
}

Literal StringTheory::get_suggestion() {
    return state_.pop_suggestion();
}

void StringTheory::backtrack_all() {
    state_.backtrack_all();
    core_.backtrack_all();
    parikh_.backtrack_all();
    if (morphism_) morphism_->backtrack_all();
    if (sft_) sft_->backtrack_all();
    if (sat_weq_) sat_weq_->backtrack_all();
}

void StringTheory::push() {
    state_.push();
    core_.push();
    parikh_.push();
    if (extf_) extf_->push();
    if (morphism_) morphism_->push();
    if (sft_) sft_->push();
    if (sat_weq_) sat_weq_->push();
}

void StringTheory::pop() {
    if (sat_weq_) sat_weq_->pop();
    if (sft_) sft_->pop();
    if (morphism_) morphism_->pop();
    if (extf_) extf_->pop();
    parikh_.pop();
    core_.pop();
    state_.pop();
    reset_fmf_state();
}

void StringTheory::reset_fmf_state() {
    fmf_initialized_ = false;
    fmf_vars_.clear();
    fmf_sum_term_ = nullptr;
    fmf_guards_.clear();
}

bool StringTheory::check_fmf() {
    if (!state_.config().strings_fmf) return false;

    if (!fmf_initialized_) {
        fmf_initialized_ = true;
        std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen;
        std::vector<Term*> len_terms;
        for (CCTerm* ct : state_.string_terms()) {
            if (!ct || !ct->flat_term()) continue;
            Term* t = ct->flat_term();
            if (StringState::is_string_const(t)) continue;
            if (!t->is_application()) continue;
            FunctionSymbol* fn = t->as_app()->function();
            if (!fn || !fn->is_uninterpreted()) continue;
            std::string_view nm = fn->name();
            if (!nm.empty() && nm[0] == '@') continue;
            if (seen.insert(t).second) {
                fmf_vars_.push_back(ct);
                len_terms.push_back(state_.mk_len(t));
            }
        }
        if (!len_terms.empty()) {
            fmf_sum_term_ = state_.mk_int_add(len_terms);
        }
    }

    if (!fmf_sum_term_ || fmf_vars_.empty()) return false;

    // Sum current LinArSolve lower bounds to skip trivially unsatisfiable budgets.
    int64_t sum_lb = 0;
    for (CCTerm* ct : fmf_vars_) {
        LenBounds lb = state_.get_len_bounds(ct);
        if (lb.has_lb && lb.lb > BigInt(0) && lb.lb.fits_i64()) {
            int64_t v = lb.lb.to_i64();
            if (v > 0 && sum_lb <= 1000000 - v) sum_lb += v;
        }
    }

    static constexpr int64_t kFmfLadder[] = {0, 1, 2, 4, 8, 16, 32, 64, 128, 256, 512};
    for (int64_t K : kFmfLadder) {
        auto it = fmf_guards_.find(K);
        if (it != fmf_guards_.end()) {
            Term* bound = it->second;
            Literal b_lit = state_.clausifier().find_literal(bound);
            if (b_lit.is_null()) continue;
            if (state_.engine().is_true(b_lit)) {
                return false; // Already searching within sum(len) <= K!
            }
            if (state_.engine().is_false(b_lit)) {
                continue; // Budget K refuted (sum >= K+1 learned!); try next K.
            }
            // Undecided existing bound atom: prioritize (sum <= K) = true immediately.
            state_.engine().set_preferred_sign(b_lit.get_atom(), b_lit.is_negated());
            state_.engine().bump_atom_activity(b_lit.get_atom());
            state_.suggest_decision_term(bound);
            return true;
        }

        if (K < sum_lb) continue;

        Term* k_term = state_.mk_int(K);
        Term* bound = state_.mk_int_le(fmf_sum_term_, k_term);
        fmf_guards_.emplace(K, bound);

        // Emit exact tautology `(sum <= K) \/ ~(sum <= K)` and prioritize `(sum <= K)`.
        // Refuting `(sum <= K)` automatically learns `sum >= K + 1` in LinArSolve!
        Term* taut = state_.th().mk_or(bound, state_.th().mk_not(bound));
        state_.emit_global_lemma(taut, /*is_split=*/false);
        if (state_.has_conflict()) return true;

        Literal b_lit = state_.clausifier().find_literal(bound);
        if (!b_lit.is_null()) {
            if (state_.engine().is_true(b_lit)) return false;
            if (state_.engine().is_false(b_lit)) continue;
            state_.engine().set_preferred_sign(b_lit.get_atom(), b_lit.is_negated());
            state_.engine().bump_atom_activity(b_lit.get_atom());
            state_.suggest_decision_term(bound);
            return true;
        }
        if (state_.sent_lemma()) return true;
    }

    // All ladder bounds refuted: continue unbounded so UNSAT/large-model solving completes.
    return false;
}

Clause* StringTheory::checkpoint() {
    if (state_.string_terms().empty()) return nullptr;
    // Ultra-cheap constant-constant EQC conflict check only (no lemmas or splits).
    return base_.check_const_conflict_fast();
}

bool StringTheory::has_unhandled_constraints() {
    // Soundness guard: if extended function reasoning is disabled via :strings-exp=false
    // while unreduced extended functions/predicates remain active, mark incomplete!
    if (!state_.config().strings_exp) {
        for (CCAppTerm* app : state_.extf_terms()) {
            if (app->func()->name() != smtlib::STR_TO_CODE && !state_.is_reduced_global(app->flat_term())) {
                return true;
            }
        }
        for (const ActivePred& ap : state_.active_preds()) {
            if (!ap.term) continue;
            std::string_view nm = ap.term->function()->name();
            if (nm != smtlib::STR_IN_RE && nm != smtlib::STR_IN_RE_LEGACY) {
                Term* rk = state_.pred_red_key(ap);
                if (!state_.is_reduced_global(rk) && !state_.is_reduced_sat(rk)) {
                    return true;
                }
            }
        }
    }
    return false;
}

Clause* StringTheory::final_check() {
    if (state_.string_terms().empty() && state_.active_preds().empty() &&
        state_.extf_terms().empty() && state_.len_terms().empty() &&
        state_.reglan_terms().empty()) {
        return nullptr;
    }

    state_.reset_check_state();

    auto done_or_conflict = [&](Clause* c) -> std::pair<bool, Clause*> {
        if (c) return {true, c};
        if (state_.has_conflict()) return {true, state_.take_conflict()};
        if (state_.sent_lemma()) return {true, nullptr};
        return {false, nullptr};
    };

    // 0. Early MorphismSolver check at pristine EQCs (before BaseSolver::check_init introduces
    //    empty-string decisions `x = ""` that could collapse intermediate replace_all chains).
    bool rebuilt_early = false;
    if (morphism_ && morphism_->has_replace_all()) {
        state_.rebuild_eqc_info();
        rebuilt_early = true;
        if (auto [stop, c] = done_or_conflict(morphism_->check_morphisms()); stop) return c;
    }
    if (sft_ && state_.config().strings_exp && sft_->has_replace_ops()) {
        if (!rebuilt_early) {
            state_.rebuild_eqc_info();
            rebuilt_early = true;
        }
        if (auto [stop, c] = done_or_conflict(sft_->check_sft()); stop) return c;
    }

    // 0b. Early BoundedSatWeqSolver check at pristine EQCs (before BaseSolver::check_init
    //     creates `x = ""` atoms that empty-first polarity would collapse prematurely!).
    if (sat_weq_ && !state_.concat_terms().empty() &&
        (state_.config().strings_sat_bmc ||
         (state_.extf_terms().empty() && state_.active_memberships().empty()))) {
        if (!rebuilt_early) {
            state_.rebuild_eqc_info();
            rebuilt_early = true;
        }
        if (sat_weq_->check_bounded_sat(state_.config().strings_sat_bmc)) {
            return state_.has_conflict() ? state_.take_conflict() : nullptr;
        }
    }

    // 0c. Early level-0 ground constant folding for extended functions (before BaseSolver::check_init
    //     emits `x = ""` split atoms on deterministically-constant chains like 1MB str.replace/indexof).
    if (extf_ && state_.config().strings_exp && !state_.extf_terms().empty() &&
        state_.engine().get_decide_level() == 0) {
        if (!rebuilt_early) {
            state_.rebuild_eqc_info();
            rebuilt_early = true;
        }
        if (auto [stop, c] = done_or_conflict(base_.check_const_conflict_fast()); stop) return c;
        if (auto [stop, c] = done_or_conflict(extf_->check_ground_const_fold()); stop) return c;
    }

    // 1. BaseSolver::check_init (EQC tables, duplicate const conflicts, length axiom intro)
    if (auto [stop, c] = done_or_conflict(base_.check_init()); stop) return c;

    // 2. BaseSolver::check_const_eqc (constant concat folding, len=0 <=> x="", singular concat)
    if (auto [stop, c] = done_or_conflict(base_.check_const_eqc()); stop) return c;

    // 2b. Finite Model Finding (`--strings-fmf`): bound sum(len(input_vars)) <= K before splitting.
    if (state_.config().strings_fmf) {
        if (check_fmf()) {
            return state_.has_conflict() ? state_.take_conflict() : nullptr;
        }
    }

    // 3. ExtfSolver::check_extf_eval(0) (constant substitution)
    if (extf_ && state_.config().strings_exp) {
        if (auto [stop, c] = done_or_conflict(extf_->check_extf_eval(0)); stop) return c;
    }

    // 4. PeriodicRewriter::check_periodic (Ostrich 2026)
    if (periodic_ && state_.config().strings_periodic) {
        if (auto [stop, c] = done_or_conflict(periodic_->check_periodic()); stop) return c;
    }

    // 5. CoreSolver::check_cycles (S-Cycle + topological EQC ordering + flat forms)
    if (auto [stop, c] = done_or_conflict(core_.check_cycles()); stop) return c;

    // 6. CoreSolver::check_flat_forms
    if (auto [stop, c] = done_or_conflict(core_.check_flat_forms()); stop) return c;

    // 7. RegExpSolver::check_memberships_eager (Z3 SymbolicDerive + Ostrich RegexLengthAbs + RegLan eqs)
    if (regexp_) {
        if (auto [stop, c] = done_or_conflict(regexp_->check_memberships_eager()); stop) return c;
    }

    // 8. CoreSolver::check_normal_forms_eq_prop (compute NFs + immediate conflicts/propagations)
    if (auto [stop, c] = done_or_conflict(core_.check_normal_forms_eq_prop()); stop) return c;

    // Enforce :strings-split-limit strictly before Parikh / Core splitting / Extf reduction / RegExp unfolding.
    auto split_limit_hit = [&]() -> bool {
        if (state_.config().split_limit >= 0 && state_.splits_used() >= state_.config().split_limit) {
            state_.set_incomplete();
            return true;
        }
        return false;
    };
    if (split_limit_hit()) return nullptr;

    // 9. ParikhRefuter::check_parikh (Z3 2026 LIA frequency refuter on hard/looping equations)
    if (state_.config().strings_parikh) {
        if (auto [stop, c] = done_or_conflict(parikh_.check_parikh()); stop) return c;
    }

    // 9b. BoundedSatWeqSolver (CaDiCaL bounded SAT word-equation witness finder + periodic pumping)
    if (sat_weq_) {
        const bool eager = state_.config().strings_sat_bmc;
        if (sat_weq_->check_bounded_sat(eager)) {
            return state_.has_conflict() ? state_.take_conflict() : nullptr;
        }
    }

    // 10. CoreSolver::check_normal_forms_eq (emit buffered length/const/Nielsen split)
    if (auto [stop, c] = done_or_conflict(core_.check_normal_forms_eq()); stop) return c;
    if (split_limit_hit()) return nullptr;

    // 11. ExtfSolver::check_extf_eval(1) (normal form substitution + containment transitivity)
    if (extf_ && state_.config().strings_exp) {
        if (auto [stop, c] = done_or_conflict(extf_->check_extf_eval(1)); stop) return c;
    }

    // 11b. MorphismSolver + SftSolver: replace_all / replace pre-image, equal-length, char-map, PCP
    if (morphism_ && state_.config().strings_exp) {
        if (auto [stop, c] = done_or_conflict(morphism_->check_morphisms()); stop) return c;
    }
    if (sft_ && state_.config().strings_exp) {
        if (auto [stop, c] = done_or_conflict(sft_->check_sft()); stop) return c;
    }

    // 12. CoreSolver::check_normal_forms_deq (disequality splitting)
    if (auto [stop, c] = done_or_conflict(core_.check_normal_forms_deq()); stop) return c;
    if (split_limit_hit()) return nullptr;

    // 13. CoreSolver::check_codes (str.to_code range & injectivity)
    if (auto [stop, c] = done_or_conflict(core_.check_codes()); stop) return c;

    // 14. CoreSolver::check_length_eqc (sync NF length sums to LinArSolve)
    if (auto [stop, c] = done_or_conflict(core_.check_length_eqc()); stop) return c;

    // 15. ExtfSolver::check_extf_reduction (stratified lazy reduction)
    if (extf_ && state_.config().strings_exp) {
        if (auto [stop, c] = done_or_conflict(extf_->check_extf_reduction()); stop) return c;
    }
    if (split_limit_hit()) return nullptr;

    // 16. RegExpSolver::check_memberships (lazy symbolic-derivative unfolding)
    if (regexp_) {
        if (auto [stop, c] = done_or_conflict(regexp_->check_memberships()); stop) return c;
    }
    if (split_limit_hit()) return nullptr;

    // 17. BaseSolver::check_cardinality (finite-length alphabet cardinality guard)
    if (auto [stop, c] = done_or_conflict(base_.check_cardinality()); stop) return c;

    if (has_unhandled_constraints()) {
        state_.set_incomplete();
    }
    return nullptr;
}

int StringTheory::check_completeness() {
    if (state_.is_incomplete()) return DPLLEngine::INCOMPLETE_THEORY;
    return DPLLEngine::COMPLETE;
}

} // namespace helix::strings
