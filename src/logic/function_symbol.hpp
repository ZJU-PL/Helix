#pragma once

#include "logic/sort.hpp"
#include <cstdint>
#include <span>
#include <string>
#include <string_view>

namespace helix {

class Term;
class TermVariable;

class FunctionSymbol {
public:
    static constexpr uint32_t INTERNAL              = 1u << 0;
    static constexpr uint32_t LEFTASSOC             = 1u << 1;
    static constexpr uint32_t RIGHTASSOC            = 2u << 1;
    static constexpr uint32_t CHAINABLE             = 3u << 1;
    static constexpr uint32_t PAIRWISE              = 4u << 1;
    static constexpr uint32_t ASSOCMASK             = 7u << 1;
    static constexpr uint32_t RETURNOVERLOAD        = 16u;
    static constexpr uint32_t MODELVALUE            = 32u;
    static constexpr uint32_t UNINTERPRETEDINTERNAL = 64u;
    static constexpr uint32_t CONSTRUCTOR           = 128u;
    static constexpr uint32_t SELECTOR              = 256u;
    static constexpr uint32_t TESTER                = 512u;
    static constexpr uint32_t NUMERALDECL           = 1024u;
    static constexpr uint32_t SPECIAL_RELATION      = 2048u;

    FunctionSymbol(uint32_t id, std::string_view name,
                   std::span<const std::string_view> indices,
                   std::span<Sort* const> param_sorts,
                   Sort* return_sort,
                   std::span<TermVariable* const> def_vars,
                   Term* definition,
                   uint32_t flags,
                   uint32_t hash)
        : id_(id), name_(name),
          indices_(indices.data()), num_indices_(static_cast<uint32_t>(indices.size())),
          param_sorts_(param_sorts.data()), num_params_(static_cast<uint32_t>(param_sorts.size())),
          return_sort_(return_sort),
          def_vars_(def_vars.data()), num_def_vars_(static_cast<uint32_t>(def_vars.size())),
          definition_(definition), flags_(flags), hash_(hash) {}

    uint32_t id() const noexcept { return id_; }
    std::string_view name() const noexcept { return name_; }
    std::span<const std::string_view> indices() const noexcept { return {indices_, num_indices_}; }
    std::span<Sort* const> param_sorts() const noexcept { return {param_sorts_, num_params_}; }
    uint32_t num_params() const noexcept { return num_params_; }
    Sort* return_sort() const noexcept { return return_sort_; }
    Theory* theory() const noexcept { return return_sort_->theory(); }
    uint32_t flags() const noexcept { return flags_; }
    uint32_t hash_code() const noexcept { return hash_; }

    std::span<TermVariable* const> definition_vars() const noexcept { return {def_vars_, num_def_vars_}; }
    Term* definition() const noexcept { return definition_; }
    void set_definition(std::span<TermVariable* const> vars, Term* def) noexcept {
        def_vars_ = vars.data();
        num_def_vars_ = static_cast<uint32_t>(vars.size());
        definition_ = def;
    }

    bool is_intern() const noexcept { return (flags_ & INTERNAL) != 0; }
    bool is_left_assoc() const noexcept { return (flags_ & ASSOCMASK) == LEFTASSOC; }
    bool is_right_assoc() const noexcept { return (flags_ & ASSOCMASK) == RIGHTASSOC; }
    bool is_chainable() const noexcept { return (flags_ & ASSOCMASK) == CHAINABLE; }
    bool is_pairwise() const noexcept { return (flags_ & ASSOCMASK) == PAIRWISE; }
    bool is_return_overload() const noexcept { return (flags_ & RETURNOVERLOAD) != 0; }
    bool is_model_value() const noexcept { return (flags_ & MODELVALUE) != 0; }
    bool is_uninterpreted_internal() const noexcept { return (flags_ & UNINTERPRETEDINTERNAL) != 0; }
    bool is_constructor() const noexcept { return (flags_ & CONSTRUCTOR) != 0; }
    bool is_selector() const noexcept { return (flags_ & SELECTOR) != 0; }
    bool is_tester() const noexcept { return (flags_ & TESTER) != 0; }
    bool is_special_relation() const noexcept { return (flags_ & SPECIAL_RELATION) != 0; }
    bool is_defined() const noexcept { return definition_ != nullptr; }

    bool is_uninterpreted() const noexcept {
        return !is_intern() || is_uninterpreted_internal();
    }

    std::string to_string() const;
    std::string indexed_name() const;

    bool matches_signature(std::string_view name,
                           std::span<const std::string_view> indices,
                           std::span<Sort* const> param_sorts,
                           Sort* ret_sort) const noexcept;

private:
    uint32_t id_;
    std::string_view name_;
    const std::string_view* indices_;
    uint32_t num_indices_;
    Sort* const* param_sorts_;
    uint32_t num_params_;
    Sort* return_sort_;
    TermVariable* const* def_vars_;
    uint32_t num_def_vars_;
    Term* definition_;
    uint32_t flags_;
    uint32_t hash_;
};

} // namespace helix
