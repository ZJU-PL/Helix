#pragma once

#include "logic/logics.hpp"
#include "logic/term.hpp"
#include "logic/theory.hpp"
#include "option/option_map.hpp"

#include <cstdint>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace helix {

class ModelBase;

namespace sygus {
struct SygusGrammar;
} // namespace sygus

struct GetValueResult {
    Term* term;
    Term* value;
};

struct AssignmentsResult {
    std::vector<std::pair<std::string, bool>> assignments;
};

struct TimeoutCoreResult {
    LBool status = LBool::UNKNOWN;
    ReasonUnknown reason = ReasonUnknown::NONE;
    std::vector<Term*> core;
    std::vector<std::string> core_names;
};

struct SynthFunSolution {
    std::string name;
    std::vector<TermVariable*> params;
    Sort* ret_sort = nullptr;
    Term* body = nullptr;
};

struct SynthResult {
    SynthStatus status = SynthStatus::UNKNOWN;
    std::vector<SynthFunSolution> solutions;
};

struct AbductResult {
    LBool status = LBool::UNKNOWN;
    std::string name;
    Term* abduct = nullptr;
};

class Script {
public:
    virtual ~Script() = default;

    virtual Theory& theory() = 0;
    virtual void set_logic(const std::string& logic) = 0;
    virtual void set_option(std::string_view opt, const OptionValue& value) = 0;
    virtual OptionValue get_option(std::string_view opt) const = 0;
    virtual void set_info(std::string_view info, const std::string& value) = 0;
    virtual std::string get_info(std::string_view info) const = 0;

    virtual void declare_sort(std::string_view sort, uint32_t arity) = 0;
    virtual void define_sort(std::string_view sort, std::span<Sort* const> params, Sort* def) = 0;
    virtual void declare_datatypes(const std::vector<Theory::RawDatatypeDecl>& decls) = 0;
    virtual void declare_fun(std::string_view fun, std::span<Sort* const> param_sorts, Sort* result_sort) = 0;
    virtual void define_fun(std::string_view fun, std::span<TermVariable* const> params,
                            Sort* result_sort, Term* definition) = 0;

    virtual void push(uint32_t levels = 1) = 0;
    virtual void pop(uint32_t levels = 1) = 0;
    virtual LBool assert_term(Term* term) = 0;
    virtual void assert_soft(Term*, const Rational&, std::string_view) {}
    virtual unsigned maximize(Term*) { return 0; }
    virtual unsigned minimize(Term*) { return 0; }
    virtual std::string get_objectives() const { return "(objectives)\n"; }
    virtual bool has_objectives() const noexcept { return false; }
    virtual LBool check_sat() = 0;
    virtual LBool check_sat_assuming(std::span<Term* const> assumptions) = 0;
    virtual std::vector<Term*> get_assertions() const = 0;
    virtual Term* get_proof() = 0;
    virtual std::string get_proof_string() { return ""; }
    virtual std::vector<Term*> get_unsat_core() = 0;
    virtual std::vector<Term*> get_unsat_assumptions() = 0;
    virtual std::vector<GetValueResult> get_value(std::span<Term* const> terms) = 0;
    virtual std::vector<std::pair<std::string, bool>> get_assignment() = 0;
    virtual std::string get_model_string() = 0;
    virtual std::string get_model_core_string(ModelCoresMode mode_override = ModelCoresMode::NONE) {
        (void)mode_override;
        throw UnsupportedOperationException("get-model-core is not supported");
    }
    virtual void block_model(BlockModelsMode mode) {
        (void)mode;
        throw UnsupportedOperationException("block-model is not supported");
    }
    virtual void block_model_values(std::span<Term* const> terms) {
        (void)terms;
        throw UnsupportedOperationException("block-model-values is not supported");
    }
    virtual TimeoutCoreResult get_timeout_core(std::span<Term* const> assumptions = {}) {
        (void)assumptions;
        throw UnsupportedOperationException("get-timeout-core is not supported");
    }

    // SyGuS, abduction, and syntax-guided term synthesis commands
    virtual void synth_fun(std::string_view name,
                           std::span<TermVariable* const> params,
                           Sort* ret_sort,
                           const sygus::SygusGrammar* grammar = nullptr) {
        (void)name;
        (void)params;
        (void)ret_sort;
        (void)grammar;
        throw UnsupportedOperationException("synth-fun is not supported");
    }
    virtual void synth_inv(std::string_view name,
                           std::span<TermVariable* const> params,
                           const sygus::SygusGrammar* grammar = nullptr) {
        (void)name;
        (void)params;
        (void)grammar;
        throw UnsupportedOperationException("synth-inv is not supported");
    }
    virtual void declare_sygus_var(TermVariable* var) {
        (void)var;
        throw UnsupportedOperationException("declare-var is not supported");
    }
    virtual void add_sygus_constraint(Term* constraint) {
        (void)constraint;
        throw UnsupportedOperationException("constraint is not supported");
    }
    virtual void add_sygus_assume(Term* assumption) {
        (void)assumption;
        throw UnsupportedOperationException("assume is not supported");
    }
    virtual void add_inv_constraint(FunctionSymbol* inv_fn,
                                    FunctionSymbol* pre_fn,
                                    FunctionSymbol* trans_fn,
                                    FunctionSymbol* post_fn) {
        (void)inv_fn;
        (void)pre_fn;
        (void)trans_fn;
        (void)post_fn;
        throw UnsupportedOperationException("inv-constraint is not supported");
    }
    virtual SynthResult check_synth() {
        throw UnsupportedOperationException("check-synth is not supported");
    }
    virtual SynthResult check_synth_next() {
        throw UnsupportedOperationException("check-synth-next is not supported");
    }
    virtual void set_sygus_feature(std::string_view feature, bool enabled) {
        (void)feature;
        (void)enabled;
        throw UnsupportedOperationException("set-feature is not supported");
    }
    virtual AbductResult get_abduct(std::string_view name,
                                    Term* goal,
                                    const sygus::SygusGrammar* grammar = nullptr) {
        (void)name;
        (void)goal;
        (void)grammar;
        throw UnsupportedOperationException("get-abduct is not supported");
    }
    virtual AbductResult get_abduct_next() {
        throw UnsupportedOperationException("get-abduct-next is not supported");
    }
    virtual Term* find_synth(std::string_view target,
                             const sygus::SygusGrammar* grammar = nullptr) {
        (void)target;
        (void)grammar;
        throw UnsupportedOperationException("find-synth is not supported");
    }
    virtual Term* find_synth_next() {
        throw UnsupportedOperationException("find-synth-next is not supported");
    }
    virtual std::vector<Term*> get_interpolants(std::span<Term* const> partition,
                                                std::span<const int> start_of_subtree) = 0;
    virtual Term* simplify(Term* term) = 0;
    virtual std::vector<std::vector<Term*>> check_all_sat(std::span<Term* const> predicates) = 0;
    virtual std::vector<std::vector<Term*>> find_implied_equality(std::span<Term* const> x,
                                                                  std::span<Term* const> y) = 0;
    virtual LBool get_consequences(std::span<Term* const> assumptions,
                                   std::span<Term* const> variables,
                                   std::vector<Term*>& out_consequences) {
        (void)assumptions;
        (void)variables;
        out_consequences.clear();
        throw UnsupportedOperationException("get-consequences is not supported");
    }
    virtual void set_initial_value(Term* var, Term* value) {
        (void)var;
        (void)value;
        throw UnsupportedOperationException("set-initial-value is not supported");
    }
    virtual void prefer(Term* formula) {
        (void)formula;
        throw UnsupportedOperationException("prefer is not supported");
    }
    virtual void reset_preferences() {
        throw UnsupportedOperationException("reset-preferences is not supported");
    }
    virtual std::string echo(const std::string& msg) { return msg; }
    virtual void reset() = 0;
    virtual void reset_assertions() = 0;
    virtual void exit() {}
    virtual void register_named_term(std::string_view name, Term* term) = 0;
    virtual Term* lookup_named_term(std::string_view name) const = 0;
    virtual void register_pattern(Term* quant, const std::vector<std::vector<Term*>>& patterns) = 0;

    virtual ReasonUnknown reason_unknown() const { return ReasonUnknown::NONE; }
    virtual std::string all_statistics() const { return "()"; }
    virtual uint32_t stack_level() const { return 0; }
};

} // namespace helix
