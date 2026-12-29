#pragma once

#include <cstdint>
#include <span>
#include <string>
#include <string_view>
#include <vector>

namespace helix {

class Theory;
class BigInt;
class Sort;
class SortSymbol;
class FunctionSymbol;

struct DataTypeConstructor {
    std::string_view name;
    std::vector<std::string_view> selectors;
    std::vector<Sort*> selector_sorts;
    FunctionSymbol* ctor_sym = nullptr;
    std::vector<FunctionSymbol*> sel_syms;
    FunctionSymbol* tester_sym = nullptr;
};

class SortSymbol {
public:
    static constexpr uint32_t FLAG_INTERNAL   = 1u << 0;
    static constexpr uint32_t FLAG_DATATYPE   = 1u << 1;
    static constexpr uint32_t FLAG_INFINITE   = 1u << 2;
    static constexpr uint32_t FLAG_NUMERIC    = 1u << 3;
    static constexpr uint32_t FLAG_SORT_VAR   = 1u << 4;
    static constexpr uint32_t FLAG_ASSOC      = 1u << 5;

    SortSymbol(Theory* theory, uint32_t id, std::string_view name, uint32_t num_params,
               Sort* def, uint32_t flags, uint32_t hash)
        : theory_(theory), id_(id), name_(name), num_params_(num_params),
          def_(def), flags_(flags), hash_(hash) {}

    Theory* theory() const noexcept { return theory_; }
    uint32_t id() const noexcept { return id_; }
    std::string_view name() const noexcept { return name_; }
    uint32_t num_params() const noexcept { return num_params_; }
    Sort* definition() const noexcept { return def_; }
    void set_definition(Sort* s) noexcept { def_ = s; }
    uint32_t flags() const noexcept { return flags_; }
    uint32_t hash_code() const noexcept { return hash_; }

    bool is_internal() const noexcept { return (flags_ & FLAG_INTERNAL) != 0; }
    bool is_datatype() const noexcept { return (flags_ & FLAG_DATATYPE) != 0; }
    bool is_sort_variable() const noexcept { return (flags_ & FLAG_SORT_VAR) != 0; }
    bool is_numeric() const noexcept { return (flags_ & FLAG_NUMERIC) != 0; }
    bool is_defined() const noexcept { return def_ != nullptr; }

    void set_sort_var_pos(uint32_t pos) noexcept { sort_var_pos_ = pos; }
    uint32_t sort_var_pos() const noexcept { return sort_var_pos_; }

    void set_datatype_info(std::vector<Sort*> params, std::vector<DataTypeConstructor> ctors) {
        dt_params_ = std::move(params);
        dt_ctors_ = std::move(ctors);
        flags_ |= FLAG_DATATYPE;
    }
    const std::vector<Sort*>& dt_params() const noexcept { return dt_params_; }
    const std::vector<DataTypeConstructor>& dt_constructors() const noexcept { return dt_ctors_; }
    std::vector<DataTypeConstructor>& dt_constructors_mut() noexcept { return dt_ctors_; }

    void set_cardinality(int64_t card) noexcept { cardinality_ = card; }
    int64_t cardinality() const noexcept { return cardinality_; } // -1 = infinite / unknown

private:
    Theory* theory_;
    uint32_t id_;
    std::string_view name_;
    uint32_t num_params_;
    Sort* def_;
    uint32_t flags_;
    uint32_t hash_;
    uint32_t sort_var_pos_ = 0;
    int64_t cardinality_ = -1;
    std::vector<Sort*> dt_params_;
    std::vector<DataTypeConstructor> dt_ctors_;
};

class Sort {
public:
    Sort(SortSymbol* sym, uint32_t id, std::span<const std::string_view> indices,
         std::span<Sort* const> args, uint32_t hash)
        : sym_(sym), id_(id), indices_(indices.data()), num_indices_(static_cast<uint32_t>(indices.size())),
          args_(args.data()), num_args_(static_cast<uint32_t>(args.size())), hash_(hash) {}

    SortSymbol* symbol() const noexcept { return sym_; }
    Theory* theory() const noexcept { return sym_->theory(); }
    uint32_t id() const noexcept { return id_; }
    std::string_view name() const noexcept { return sym_->name(); }

    std::span<const std::string_view> indices() const noexcept { return {indices_, num_indices_}; }
    std::span<Sort* const> args() const noexcept { return {args_, num_args_}; }
    uint32_t num_indices() const noexcept { return num_indices_; }
    uint32_t num_args() const noexcept { return num_args_; }
    uint32_t hash_code() const noexcept { return hash_; }

    Sort* real_sort() const noexcept { return real_sort_ ? real_sort_ : const_cast<Sort*>(this); }
    void set_real_sort(Sort* s) noexcept { real_sort_ = s; }

    bool is_internal() const noexcept { return sym_->is_internal(); }
    bool is_numeric_sort() const noexcept { return real_sort()->sym_->is_numeric(); }
    bool is_int_sort() const noexcept { return real_sort()->is_internal() && real_sort()->name() == "Int"; }
    bool is_real_sort() const noexcept { return real_sort()->is_internal() && real_sort()->name() == "Real"; }
    bool is_bool_sort() const noexcept { return real_sort()->is_internal() && real_sort()->name() == "Bool"; }
    bool is_array_sort() const noexcept { return real_sort()->is_internal() && real_sort()->name() == "Array" && real_sort()->num_args_ == 2; }
    bool is_bitvec_sort() const noexcept { return real_sort()->is_internal() && real_sort()->name() == "BitVec" && real_sort()->num_indices_ == 1; }
    bool is_fp_sort() const noexcept { return real_sort()->is_internal() && real_sort()->name() == "FloatingPoint" && real_sort()->num_indices_ == 2; }
    bool is_rm_sort() const noexcept { return real_sort()->is_internal() && real_sort()->name() == "RoundingMode"; }
    bool is_finite_field_sort() const noexcept { return real_sort()->is_internal() && real_sort()->name() == "FiniteField" && real_sort()->num_indices_ == 1; }
    bool is_datatype_sort() const noexcept { return real_sort()->sym_->is_datatype(); }
    bool is_string_sort() const noexcept { return real_sort()->is_internal() && real_sort()->name() == "String"; }
    bool is_reglan_sort() const noexcept { return real_sort()->is_internal() && real_sort()->name() == "RegLan"; }
    bool is_parametric() const noexcept;

    uint32_t bitvec_width() const noexcept;
    uint32_t fp_exp_width() const noexcept;
    uint32_t fp_sig_width() const noexcept;
    uint32_t fp_ieee_bv_width() const noexcept { return fp_exp_width() + fp_sig_width(); }
    BigInt ff_order() const;

    bool equals_sort(const Sort* other) const noexcept {
        return other && (this == other || real_sort() == other->real_sort());
    }

    std::string to_string() const;
    std::string indexed_name() const;

    Sort* map_sort(std::span<Sort* const> sort_args) const;

private:
    SortSymbol* sym_;
    uint32_t id_;
    const std::string_view* indices_;
    uint32_t num_indices_;
    Sort* const* args_;
    uint32_t num_args_;
    Sort* real_sort_ = nullptr;
    uint32_t hash_;
};

} // namespace helix
