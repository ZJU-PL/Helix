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
    virtual std::vector<Term*> get_interpolants(std::span<Term* const> partition,
                                                std::span<const int> start_of_subtree) = 0;
    virtual Term* simplify(Term* term) = 0;
    virtual std::vector<std::vector<Term*>> check_all_sat(std::span<Term* const> predicates) = 0;
    virtual std::vector<std::vector<Term*>> find_implied_equality(std::span<Term* const> x,
                                                                  std::span<Term* const> y) = 0;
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
