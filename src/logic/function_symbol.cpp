#include "logic/function_symbol.hpp"
#include "logic/print_term.hpp"

namespace smtinterpol {

std::string FunctionSymbol::indexed_name() const {
    std::string quoted = print_term::quote_identifier(name_);
    if (num_indices_ == 0) return quoted;
    std::string res = "(_ " + quoted;
    for (uint32_t i = 0; i < num_indices_; ++i) {
        res.push_back(' ');
        res.append(indices_[i]);
    }
    res.push_back(')');
    return res;
}

std::string FunctionSymbol::to_string() const {
    return indexed_name();
}

bool FunctionSymbol::matches_signature(std::string_view name,
                                       std::span<const std::string_view> indices,
                                       std::span<Sort* const> param_sorts,
                                       Sort* ret_sort) const noexcept {
    if (name_ != name) return false;
    if (return_sort_ != ret_sort) return false;
    if (num_indices_ != indices.size() || num_params_ != param_sorts.size()) return false;
    for (uint32_t i = 0; i < num_indices_; ++i) {
        if (indices_[i] != indices[i]) return false;
    }
    for (uint32_t i = 0; i < num_params_; ++i) {
        if (param_sorts_[i] != param_sorts[i]) return false;
    }
    return true;
}

} // namespace smtinterpol
