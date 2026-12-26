#include "theory/strings/string_theory.hpp"

#include "logic/smtlib_constants.hpp"
#include "theory/strings/extf_solver.hpp"
#include "theory/strings/periodic_rewriter.hpp"
#include "theory/strings/regexp_solver.hpp"

namespace helix::strings {

StringTheory::StringTheory(DPLLEngine& engine, CClosure& cc, LinArSolve& linar, Clausifier& clausifier)
    : state_(engine, cc, linar, clausifier),
      base_(state_),
      core_(state_),
      parikh_(state_),
      model_builder_(state_, core_) {
    regexp_ = std::make_unique<RegExpSolver>(state_);
    extf_ = std::make_unique<ExtfSolver>(state_);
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
                if (!StringState::is_string_const(lf) && !StringState::is_string_const(rf)) {
                    return a->get_pos_lit();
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

void StringTheory::backtrack_all() {
    state_.backtrack_all();
    core_.backtrack_all();
    parikh_.backtrack_all();
}

void StringTheory::push() {
    state_.push();
    core_.push();
    parikh_.push();
}

void StringTheory::pop() {
    parikh_.pop();
    core_.pop();
    state_.pop();
}

Clause* StringTheory::checkpoint() {
    if (state_.string_terms().empty()) return nullptr;
    // Ultra-cheap constant-constant EQC conflict check only (no lemmas or splits).
    return base_.check_const_conflict_fast();
}

bool StringTheory::has_unhandled_constraints() const {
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
            if (nm != smtlib::STR_IN_RE && nm != smtlib::STR_IN_RE_LEGACY &&
                !state_.is_reduced_global(ap.term) && !state_.is_reduced_sat(ap.term)) {
                return true;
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

    // 1. BaseSolver::check_init (EQC tables, duplicate const conflicts, length axiom intro)
    if (auto [stop, c] = done_or_conflict(base_.check_init()); stop) return c;

    // 2. BaseSolver::check_const_eqc (constant concat folding, len=0 <=> x="", singular concat)
    if (auto [stop, c] = done_or_conflict(base_.check_const_eqc()); stop) return c;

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

    // 10. CoreSolver::check_normal_forms_eq (emit buffered length/const/Nielsen split)
    if (auto [stop, c] = done_or_conflict(core_.check_normal_forms_eq()); stop) return c;
    if (split_limit_hit()) return nullptr;

    // 11. ExtfSolver::check_extf_eval(1) (normal form substitution + containment transitivity)
    if (extf_ && state_.config().strings_exp) {
        if (auto [stop, c] = done_or_conflict(extf_->check_extf_eval(1)); stop) return c;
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
