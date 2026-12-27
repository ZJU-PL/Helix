#pragma once

#include "logic/function_symbol.hpp"
#include "logic/script.hpp"
#include "logic/sort.hpp"
#include "logic/term.hpp"
#include "logic/theory.hpp"
#include "option/option_map.hpp"
#include "sygus/sygus_cegis.hpp"
#include "sygus/sygus_grammar.hpp"
#include "sygus/sygus_pbe.hpp"
#include "sygus/sygus_single_inv.hpp"
#include "sygus/sygus_smart_enum.hpp"
#include "sygus/sygus_unif.hpp"
#include "sygus/sygus_verifier.hpp"
#include "util/timeout.hpp"

#include <cstdint>
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace helix::sygus {

struct InvConstraintDecl {
    FunctionSymbol* inv = nullptr;
    FunctionSymbol* pre = nullptr;
    FunctionSymbol* trans = nullptr;
    FunctionSymbol* post = nullptr;
};

// Top-level SyGuS-IF 2.1 synthesis coordinator.
// Manages synth-fun/synth-inv/declare-var/constraint/assume/inv-constraint declarations,
// incremental push/pop/reset, thin CHC invariant bridge for inv-constraint, and
// CEGIS synthesis with optional independent --check-synth-sol verification.
class SygusSolver {
public:
    SygusSolver(Theory& th, const OptionMap& opts, const TimeoutHandler* timeout = nullptr);

    Theory& theory() noexcept { return th_; }
    const Theory& theory() const noexcept { return th_; }

    // Declarations (matching Script interface + convenience overloads)
    FunctionSymbol* synth_fun(std::string_view name,
                              std::span<TermVariable* const> params,
                              Sort* ret_sort,
                              const SygusGrammar* grammar = nullptr);
    FunctionSymbol* synth_inv(std::string_view name,
                              std::span<TermVariable* const> params,
                              const SygusGrammar* grammar = nullptr);
    void declare_sygus_var(TermVariable* var);
    TermVariable* declare_sygus_var(std::string_view name, Sort* sort);

    void add_constraint(Term* constraint);
    void add_sygus_constraint(Term* constraint) { add_constraint(constraint); }
    void add_assume(Term* assumption);
    void add_sygus_assume(Term* assumption) { add_assume(assumption); }

    void add_inv_constraint(FunctionSymbol* inv,
                            FunctionSymbol* pre,
                            FunctionSymbol* trans,
                            FunctionSymbol* post);
    void add_inv_constraint(std::string_view inv_name,
                            std::string_view pre_name,
                            std::string_view trans_name,
                            std::string_view post_name);

    // Feature flags (`set-feature`); returns true if feature is supported.
    bool set_feature(std::string_view feature, bool enabled);
    bool is_feature_enabled(std::string_view feature) const noexcept;

    // Background axioms from `define-fun-rec` and timeout cancellation handle.
    void set_rec_fun_axioms(std::span<Term* const> axioms);
    void set_timeout_handler(const TimeoutHandler* timeout) noexcept { timeout_ = timeout; }

    // Synthesis entry points
    SynthResult check_synth();
    SynthResult check_synth_next();

    // Incremental scope management
    void push(uint32_t levels = 1);
    void pop(uint32_t levels = 1);
    void reset();

    // Inspection helpers
    const std::vector<SynthFunDecl>& synth_funs() const noexcept { return synth_funs_; }
    const std::vector<TermVariable*>& sygus_vars() const noexcept { return sygus_vars_; }
    const std::vector<Term*>& constraints() const noexcept { return constraints_; }
    const std::vector<Term*>& assumes() const noexcept { return assumes_; }
    const std::vector<InvConstraintDecl>& inv_constraints() const noexcept { return inv_constraints_; }
    bool has_synth_funs() const noexcept { return !synth_funs_.empty(); }
    const SynthResult& last_result() const noexcept { return last_result_; }
    const CegisStats& last_cegis_stats() const noexcept { return last_cegis_stats_; }
    const SmartEnumStats& last_smart_enum_stats() const noexcept { return last_smart_enum_stats_; }
    const UnifStats& last_unif_stats() const noexcept { return last_unif_stats_; }
    const SingleInvStats& last_si_stats() const noexcept { return last_si_stats_; }

    // Checks whether `t` is syntactically derivable from `grammar` (used to check whether
    // a CHC-synthesized invariant already falls inside a restricted user grammar).
    static bool term_matches_grammar(Theory& th, const SygusGrammar& grammar, Term* t);

private:
    SynthResult run_synthesis(bool is_next);
    std::optional<SynthResult> try_solve_inv_via_chc(const SynthConjecture& full_conj);
    SynthConjecture build_conjecture() const;
    Term* expand_fun_call(FunctionSymbol* fn, std::span<Term* const> args) const;

    Theory& th_;
    const OptionMap& opts_;
    const TimeoutHandler* timeout_ = nullptr;

    std::vector<SynthFunDecl> synth_funs_;
    std::unordered_map<std::string, size_t> name_to_idx_;
    std::unordered_map<FunctionSymbol*, size_t> fn_to_idx_;
    std::vector<TermVariable*> sygus_vars_;
    std::unordered_set<TermVariable*> sygus_var_set_;
    std::vector<Term*> constraints_;
    std::vector<Term*> assumes_;
    std::vector<InvConstraintDecl> inv_constraints_;
    std::vector<Term*> rec_fun_axioms_;
    std::unordered_map<std::string, bool> features_;

    std::vector<std::vector<Term*>> prev_solution_bodies_;
    SynthResult last_result_;
    CegisStats last_cegis_stats_;
    SmartEnumStats last_smart_enum_stats_;
    UnifStats last_unif_stats_;
    SingleInvStats last_si_stats_;

    struct ScopeMark {
        size_t synth_funs_size = 0;
        size_t sygus_vars_size = 0;
        size_t constraints_size = 0;
        size_t assumes_size = 0;
        size_t inv_constraints_size = 0;
    };
    std::vector<ScopeMark> scope_marks_;
};

} // namespace helix::sygus
