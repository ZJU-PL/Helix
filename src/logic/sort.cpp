#include "logic/sort.hpp"
#include "logic/bigint.hpp"
#include "logic/print_term.hpp"
#include "logic/theory.hpp"
#include "logic/exceptions.hpp"

namespace helix {

bool Sort::is_parametric() const noexcept {
    if (sym_->is_sort_variable()) return true;
    for (uint32_t i = 0; i < num_args_; ++i) {
        if (args_[i]->is_parametric()) return true;
    }
    return false;
}

uint32_t Sort::bitvec_width() const noexcept {
    const Sort* rs = real_sort();
    if (!rs->is_bitvec_sort()) return 0;
    const auto& s = rs->indices_[0];
    uint32_t w = 0;
    for (char c : s) {
        w = w * 10 + static_cast<uint32_t>(c - '0');
    }
    return w;
}

uint32_t Sort::fp_exp_width() const noexcept {
    const Sort* rs = real_sort();
    if (!rs->is_fp_sort()) return 0;
    const auto& s = rs->indices_[0];
    uint32_t w = 0;
    for (char c : s) {
        w = w * 10 + static_cast<uint32_t>(c - '0');
    }
    return w;
}

uint32_t Sort::fp_sig_width() const noexcept {
    const Sort* rs = real_sort();
    if (!rs->is_fp_sort()) return 0;
    const auto& s = rs->indices_[1];
    uint32_t w = 0;
    for (char c : s) {
        w = w * 10 + static_cast<uint32_t>(c - '0');
    }
    return w;
}

BigInt Sort::ff_order() const {
    const Sort* rs = real_sort();
    if (!rs->is_finite_field_sort()) return BigInt::zero();
    return BigInt(rs->indices_[0]);
}

std::string Sort::indexed_name() const {
    std::string quoted = print_term::quote_identifier(sym_->name());
    if (num_indices_ == 0) return quoted;
    std::string res = "(_ " + quoted;
    for (uint32_t i = 0; i < num_indices_; ++i) {
        res.push_back(' ');
        res.append(indices_[i]);
    }
    res.push_back(')');
    return res;
}

std::string Sort::to_string() const {
    if (num_args_ == 0) {
        return indexed_name();
    }
    std::string res = "(" + indexed_name();
    for (uint32_t i = 0; i < num_args_; ++i) {
        res.push_back(' ');
        res.append(args_[i]->to_string());
    }
    res.push_back(')');
    return res;
}

Sort* Sort::map_sort(std::span<Sort* const> sort_args) const {
    if (sym_->is_sort_variable()) {
        uint32_t pos = sym_->sort_var_pos();
        if (pos >= sort_args.size()) {
            throw SMTLIBException("Sort variable position out of bounds");
        }
        return sort_args[pos];
    }
    if (num_args_ == 0) return const_cast<Sort*>(this);
    bool changed = false;
    std::vector<Sort*> mapped(num_args_);
    for (uint32_t i = 0; i < num_args_; ++i) {
        mapped[i] = args_[i]->map_sort(sort_args);
        if (mapped[i] != args_[i]) changed = true;
    }
    if (!changed) return const_cast<Sort*>(this);
    return theory()->get_sort(sym_, indices(), mapped);
}

} // namespace helix
