#pragma once

#include "dpll/dpll_engine.hpp"
#include "dpll/i_theory.hpp"
#include "theory/strings/base_solver.hpp"
#include "theory/strings/core_solver.hpp"
#include "theory/strings/parikh_refuter.hpp"
#include "theory/strings/string_model.hpp"
#include "theory/strings/string_state.hpp"

#include <memory>
#include <unordered_map>

namespace helix::strings {

class BoundedSatWeqSolver;
class ExtfSolver;
class MorphismSolver;
class PeriodicRewriter;
class RegExpSolver;
class SftSolver;

// Native incremental CDCL(T) theory solver for SMT-LIB 2.6 Strings & RegLan.
// Implements cvc5's stratified Strategy pipeline fused with:
//   - Ostrich 2026 PeriodicRewriter & RegexLengthAbs
//   - Z3 2026 SymbolicDerive & ParikhRefuter
class StringTheory : public ITheory {
public:
    StringTheory(DPLLEngine& engine, CClosure& cc, LinArSolve& linar, Clausifier& clausifier);
    ~StringTheory() override;

    // Configuration (mirrors OptionMap :strings-* options)
    void set_config(const StringConfig& cfg) noexcept { state_.set_config(cfg); }
    const StringConfig& config() const noexcept { return state_.config(); }
    StringConfig& config() noexcept { return state_.config(); }

    // Registration hooks called by Clausifier
    void register_term(Term* t, CCTerm* cc_term);
    void register_predicate(Literal pos_lit, CCAppTerm* cc_app, ApplicationTerm* term);

    // Model construction hook called by ModelBuilder::build()
    void build_model(std::unordered_map<CCTerm*, Term*>& class_vals);
    bool is_unmaterialized_string_rep(CCTerm* rep) const noexcept {
        return model_builder_.is_unmaterialized_rep(rep);
    }

    // Ground regex match & equivalence hooks for Clausifier / ModelBuilder (--check-models)
    RegexMatchFn regex_match_fn() const;
    std::optional<bool> check_regex_equiv(Term* r1, Term* r2) const;

    // Accessors
    StringState& state() noexcept { return state_; }
    const StringState& state() const noexcept { return state_; }
    CoreSolver& core_solver() noexcept { return core_; }

    // ITheory interface
    Clause* start_check() override;
    void end_check() override;
    Clause* set_literal(Literal lit) override;
    void backtrack_literal(Literal lit) override;
    Clause* checkpoint() override;
    Clause* final_check() override;
    Literal get_propagated_literal() override { return Literal(); }
    Clause* get_unit_clause(Literal) override { return nullptr; }
    Literal get_suggestion() override;
    Literal select_polarity(Literal lit) override;
    int check_completeness() override;
    void backtrack_all() override;
    void push() override;
    void pop() override;
    std::string name() const override { return "StringTheory"; }

private:
    bool has_unhandled_constraints();
    // Finite Model Finding (`--strings-fmf`): enforces a backtrack-safe geometric
    // upper bound `B_K => sum(len(input_vars)) <= K` (K = 0,1,2,4,...,512).
    // Returns true if a new FMF guard decision was queued or a conflict occurred.
    bool check_fmf();
    void reset_fmf_state();

    StringState state_;
    BaseSolver base_;
    CoreSolver core_;
    ParikhRefuter parikh_;
    StringModelBuilder model_builder_;

    // Sub-solvers plugged in when Phase 3 (extf) and Phase 4 (regex) are linked.
    std::unique_ptr<BoundedSatWeqSolver> sat_weq_;
    std::unique_ptr<ExtfSolver> extf_;
    std::unique_ptr<MorphismSolver> morphism_;
    std::unique_ptr<SftSolver> sft_;
    std::unique_ptr<PeriodicRewriter> periodic_;
    std::unique_ptr<RegExpSolver> regexp_;

    // FMF state (reset on start_check() and pop())
    bool fmf_initialized_ = false;
    std::vector<CCTerm*> fmf_vars_;
    Term* fmf_sum_term_ = nullptr;
    std::unordered_map<int64_t, Term*> fmf_guards_;
};

} // namespace helix::strings
