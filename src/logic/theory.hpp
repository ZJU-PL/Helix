#pragma once

#include "logic/function_symbol.hpp"
#include "logic/logics.hpp"
#include "logic/sort.hpp"
#include "logic/term.hpp"
#include "theory/fp/rounding_mode.hpp"
#include "util/arena.hpp"
#include "util/hash_utils.hpp"
#include "util/linked_hash_map.hpp"

#include <deque>
#include <functional>
#include <string>
#include <string_view>
#include <unordered_map>
#include <vector>

namespace helix {

class Theory {
public:
    using FunFactoryFn = std::function<FunctionSymbol*(
        Theory&, std::string_view name,
        std::span<const std::string_view> indices,
        std::span<Sort* const> param_sorts,
        Sort* return_sort)>;

    Theory();
    explicit Theory(const Logics& logic);
    ~Theory();

    Theory(const Theory&) = delete;
    Theory& operator=(const Theory&) = delete;

    void set_logic(const Logics& logic);
    const Logics& logic() const noexcept { return logic_; }
    bool has_logic() const noexcept { return has_logic_; }
    bool has_defined_funs() const noexcept { return has_defined_funs_; }

    void set_global_declarations(bool g) noexcept { global_declarations_ = g; }
    bool global_declarations() const noexcept { return global_declarations_; }

    void push();
    void pop();
    void reset();

    // Predefined sorts
    Sort* bool_sort() const noexcept { return bool_sort_; }
    Sort* int_sort() const noexcept { return int_sort_; }
    Sort* real_sort() const noexcept { return real_sort_; }
    Sort* rm_sort() const noexcept { return rm_sort_; }
    Sort* string_sort() const noexcept { return string_sort_; }
    Sort* reglan_sort() const noexcept { return reglan_sort_; }
    Sort* get_sort(std::string_view name, std::span<Sort* const> args = {});
    Sort* get_sort(std::string_view name, std::span<const std::string_view> indices,
                   std::span<Sort* const> args = {});
    Sort* get_sort(SortSymbol* sym, std::span<const std::string_view> indices,
                   std::span<Sort* const> args);
    Sort* get_array_sort(Sort* index_sort, Sort* elem_sort);
    Sort* get_bitvec_sort(uint32_t width);
    Sort* get_fp_sort(uint32_t eb, uint32_t sb);
    Sort* get_rm_sort();
    Sort* get_string_sort();
    Sort* get_reglan_sort();
    Sort* get_finite_field_sort(const BigInt& order);
    Sort* create_sort_variable(std::string_view name, uint32_t pos);
    SortSymbol* lookup_sort_symbol(std::string_view name) const;

    // Sort declarations
    SortSymbol* declare_sort(std::string_view name, uint32_t arity);
    SortSymbol* declare_internal_sort(std::string_view name, uint32_t arity, uint32_t flags = SortSymbol::FLAG_INTERNAL);
    void define_sort(std::string_view name, std::span<Sort* const> params, Sort* def);

    // Datatype declarations
    struct RawCtorDecl {
        std::string name;
        std::vector<std::string> selectors;
        std::vector<Sort*> selector_sorts; // unresolved or resolved
    };
    struct RawDatatypeDecl {
        std::string name;
        std::vector<Sort*> sort_params;
        std::vector<RawCtorDecl> ctors;
    };
    void declare_datatypes(const std::vector<RawDatatypeDecl>& decls);
    // Strict SMT-LIB logic validation (invoked on user declarations/assertions when :strict-logic-check is true)
    void validate_sort_for_logic(Sort* s, std::string_view context) const;
    void validate_fun_decl_for_logic(std::string_view name, std::span<Sort* const> param_sorts, Sort* return_sort) const;
    void validate_datatype_for_logic(const std::vector<RawDatatypeDecl>& decls) const;
    void validate_term_for_logic(Term* t) const;
    SortSymbol* declare_datatype_symbol(std::string_view name, uint32_t arity);
    void register_datatype_constructors(SortSymbol* dt_sym,
                                        std::vector<Sort*> params,
                                        std::vector<DataTypeConstructor> ctors);
    FunctionSymbol* instantiate_dt_constructor(SortSymbol* dt_sym, size_t ctor_idx,
                                               std::span<Sort* const> dt_args);
    FunctionSymbol* instantiate_dt_selector(SortSymbol* dt_sym, size_t ctor_idx, size_t sel_idx,
                                            std::span<Sort* const> dt_args);
    FunctionSymbol* instantiate_dt_tester(SortSymbol* dt_sym, std::string_view ctor_name,
                                          Sort* dt_sort);

    // Function declarations & lookup
    FunctionSymbol* declare_fun(std::string_view name, std::span<Sort* const> param_sorts, Sort* return_sort);
    FunctionSymbol* define_fun(std::string_view name, std::span<TermVariable* const> params,
                               Sort* return_sort, Term* definition);
    FunctionSymbol* declare_internal_function(std::string_view name,
                                              std::span<Sort* const> param_sorts,
                                              Sort* return_sort, uint32_t flags);
    FunctionSymbol* declare_internal_function(std::string_view name,
                                              std::span<const std::string_view> indices,
                                              std::span<Sort* const> param_sorts,
                                              Sort* return_sort, uint32_t flags);
    FunctionSymbol* get_function(std::string_view name, std::span<Sort* const> param_sorts = {});
    FunctionSymbol* get_function_with_result(std::string_view name,
                                             std::span<const std::string_view> indices,
                                             Sort* result_sort,
                                             std::span<Sort* const> param_sorts);
    FunctionSymbol* lookup_declared_fun(std::string_view name) const;
    FunctionSymbol* get_or_create_model_value(std::string_view name, Sort* sort);
    FunctionSymbol* get_or_create_fresh_aux_fun(std::string_view prefix,
                                                std::span<Sort* const> param_sorts,
                                                Sort* ret_sort,
                                                uint32_t flags = FunctionSymbol::INTERNAL | FunctionSymbol::UNINTERPRETEDINTERNAL);
    FunctionSymbol* get_or_create_instantiated_fun(std::string_view name,
                                                   std::span<const std::string_view> indices,
                                                   std::span<Sort* const> param_sorts,
                                                   Sort* ret_sort,
                                                   uint32_t flags);
    void register_fun_factory(std::string_view name, FunFactoryFn fn);

    // Predefined function symbols & terms
    ApplicationTerm* true_term() const noexcept { return true_term_; }
    ApplicationTerm* false_term() const noexcept { return false_term_; }
    FunctionSymbol* and_fun() const noexcept { return and_fun_; }
    FunctionSymbol* or_fun() const noexcept { return or_fun_; }
    FunctionSymbol* not_fun() const noexcept { return not_fun_; }
    FunctionSymbol* implies_fun() const noexcept { return implies_fun_; }
    FunctionSymbol* xor_fun() const noexcept { return xor_fun_; }
    FunctionSymbol* get_equals_fun(Sort* s);
    FunctionSymbol* get_distinct_fun(Sort* s);
    FunctionSymbol* get_ite_fun(Sort* s);
    FunctionSymbol* get_select_fun(Sort* array_sort);
    FunctionSymbol* get_store_fun(Sort* array_sort);
    FunctionSymbol* get_const_array_fun(Sort* array_sort);
    FunctionSymbol* get_diff_fun(Sort* array_sort);
    FunctionSymbol* get_to_real_fun();
    FunctionSymbol* get_to_int_fun();
    FunctionSymbol* get_is_int_fun();

    // Special relations (Z3 extension: partial-order, linear-order, piecewise-linear-order,
    // tree-order, transitive-closure)
    enum class SpecialRelationKind : uint8_t {
        None = 0,
        PartialOrder,
        LinearOrder,
        PiecewiseLinearOrder,
        TreeOrder,
        TransitiveClosure,
    };
    static SpecialRelationKind special_relation_kind(const FunctionSymbol* fn) noexcept;
    static bool is_special_relation_name(std::string_view name) noexcept;
    FunctionSymbol* mk_special_relation(SpecialRelationKind kind, Sort* elem_sort, uint32_t index = 0);
    FunctionSymbol* mk_transitive_closure(FunctionSymbol* base_rel);
    FunctionSymbol* get_tc_base_relation(const FunctionSymbol* tc_fn) const noexcept;
    std::string_view register_tc_index_alias(FunctionSymbol* base_rel);

    // Term constructors (hash-consed)
    Term* term(std::string_view name, std::span<Term* const> params = {});
    Term* term(std::string_view name, std::span<const std::string_view> indices,
               Sort* return_sort, std::span<Term* const> params);
    ApplicationTerm* term(FunctionSymbol* fun, std::span<Term* const> params);
    ApplicationTerm* term(FunctionSymbol* fun) { return term(fun, std::span<Term* const>{}); }
    ApplicationTerm* term(FunctionSymbol* fun, Term* a);
    ApplicationTerm* term(FunctionSymbol* fun, Term* a, Term* b);
    ApplicationTerm* term(FunctionSymbol* fun, Term* a, Term* b, Term* c);

    // Convenience logical builders (matching Util / Theory)
    Term* mk_not(Term* a);
    Term* mk_and(std::span<Term* const> args);
    Term* mk_and(Term* a, Term* b);
    Term* mk_or(std::span<Term* const> args);
    Term* mk_or(Term* a, Term* b);
    Term* mk_implies(std::span<Term* const> args);
    Term* mk_implies(Term* a, Term* b);
    Term* mk_xor(std::span<Term* const> args);
    Term* mk_xor(Term* a, Term* b);
    Term* mk_eq(Term* a, Term* b);
    Term* mk_distinct(std::span<Term* const> args);
    Term* mk_ite(Term* cond, Term* t, Term* e);

    // Constants
    ConstantTerm* numeral(const BigInt& val, Sort* sort = nullptr);
    ConstantTerm* numeral(int64_t val, Sort* sort = nullptr);
    ConstantTerm* numeral(std::string_view val, Sort* sort = nullptr);
    ConstantTerm* decimal(std::string_view val);
    ConstantTerm* constant(const Rational& val, Sort* sort);
    ConstantTerm* binary(std::string_view bin_str);      // e.g. "#b1010"
    ConstantTerm* hexadecimal(std::string_view hex_str); // e.g. "#x0a"
    ConstantTerm* string_lit(std::string_view content);  // canonical UTF-8 bytes
    ConstantTerm* string_lit_from_smtlib(std::string_view smtlib_raw); // decodes SMT-LIB 2.6 \u escapes
    ConstantTerm* bitvec_const(const BigInt& val, uint32_t width);
    ConstantTerm* fp_const(const BigInt& ieee_bv, uint32_t eb, uint32_t sb);
    ConstantTerm* fp_pos_zero(uint32_t eb, uint32_t sb);
    ConstantTerm* fp_neg_zero(uint32_t eb, uint32_t sb);
    ConstantTerm* fp_pos_inf(uint32_t eb, uint32_t sb);
    ConstantTerm* fp_neg_inf(uint32_t eb, uint32_t sb);
    ConstantTerm* fp_nan(uint32_t eb, uint32_t sb);
    ApplicationTerm* rm_const(fp::RoundingMode rm);
    static bool is_rm_const(const Term* t, fp::RoundingMode* out = nullptr) noexcept;
    static BigInt canonicalize_fp_ieee_bv(const BigInt& bv, uint32_t eb, uint32_t sb);
    ConstantTerm* ff_const(const BigInt& val, const BigInt& order);

    // Variables, binders, annotations
    TermVariable* create_term_variable(std::string_view name, Sort* sort);
    TermVariable* create_fresh_term_variable(std::string_view prefix, Sort* sort);
    LetTerm* let(std::span<TermVariable* const> vars, std::span<Term* const> values, Term* body);
    QuantifiedFormula* forall(std::span<TermVariable* const> vars, Term* body);
    QuantifiedFormula* exists(std::span<TermVariable* const> vars, Term* body);
    QuantifiedFormula* quantified_formula(int quant, std::span<TermVariable* const> vars, Term* body);
    AnnotatedTerm* annotated_term(std::span<const Annotation> annots, Term* subterm);
    LambdaTerm* lambda(std::span<TermVariable* const> vars, Term* body);
    MatchTerm* match(Term* data_term, std::span<const MatchTerm::Case> cases);

    // Accessors for model/serialization
    const ScopedLinkedHashMap<std::string_view, SortSymbol*>& declared_sorts() const noexcept { return declared_sorts_; }
    const ScopedLinkedHashMap<std::string_view, FunctionSymbol*>& declared_funs() const noexcept { return declared_funs_; }
    const std::vector<FunctionSymbol*>& all_declared_funs_order() const noexcept { return declared_fun_order_; }

    uint32_t num_terms() const noexcept { return next_term_id_; }
    uint32_t num_sorts() const noexcept { return next_sort_id_; }
    uint32_t num_funs() const noexcept { return next_fun_id_; }

    std::string_view intern_string(std::string_view sv);
    Term* promote_to_real(Term* t);
    bool is_model_value_name(std::string_view name) const noexcept;

    // Arena helper for storing permanent arrays (e.g., free var arrays)
    TermVariable** alloc_var_array(std::span<TermVariable* const> vars);
    Term** alloc_term_array(std::span<Term* const> terms);
    Sort** alloc_sort_array(std::span<Sort* const> sorts);
    std::string_view* alloc_string_array(std::span<const std::string_view> strs);

    bool is_ira() const noexcept { return logic_.is_ira(); }
    bool is_arith_real_only() const noexcept { return logic_.is_has_reals() && !logic_.is_has_integers(); }

    // Internal symbols for solver/proofs
    FunctionSymbol* get_intern_eq_fun(Sort* s);

    // Utility: register extra builtin/overloaded symbols (e.g., proof rules)
    void declare_proof_symbols();

    static bool is_neg_constant(const Term* t) noexcept;

private:
    void init_base_symbols();
    void init_logic_symbols();
    FunctionSymbol* resolve_function(std::string_view name,
                                     std::span<const std::string_view> indices,
                                     Sort* ret_sort,
                                     std::span<Sort* const> param_sorts);
    FunctionSymbol* make_fun_symbol(std::string_view name,
                                    std::span<const std::string_view> indices,
                                    std::span<Sort* const> param_sorts,
                                    Sort* ret_sort,
                                    std::span<TermVariable* const> def_vars,
                                    Term* def,
                                    uint32_t flags);
    Sort* compute_real_sort(Sort* s);
    Sort* make_sort_internal(SortSymbol* sym, std::span<const std::string_view> indices,
                             std::span<Sort* const> args);

    ChunkedArena arena_;
    // Non-trivially-destructible nodes live in deques for pointer stability + clean RAII teardown
    std::deque<ConstantTerm> const_pool_;
    std::deque<AnnotatedTerm> annot_pool_;
    std::deque<std::vector<Annotation>> annot_vec_pool_;
    std::deque<MatchTerm> match_pool_;
    std::deque<std::vector<MatchTerm::Case>> match_case_pool_;
    std::deque<SortSymbol> sort_sym_pool_;
    std::deque<std::string> owned_strings_;

    bool has_logic_ = false;
    bool has_defined_funs_ = false;
    bool global_declarations_ = false;
    Logics logic_;

    uint32_t next_sort_sym_id_ = 0;
    uint32_t next_sort_id_ = 0;
    uint32_t next_fun_id_ = 0;
    uint32_t next_term_id_ = 0;
    uint32_t next_fresh_var_id_ = 0;
    uint32_t next_fresh_fun_id_ = 0;

    Sort* bool_sort_ = nullptr;
    Sort* int_sort_ = nullptr;
    Sort* real_sort_ = nullptr;
    Sort* rm_sort_ = nullptr;
    Sort* string_sort_ = nullptr;
    Sort* reglan_sort_ = nullptr;
    SortSymbol* array_sym_ = nullptr;
    SortSymbol* bitvec_sym_ = nullptr;
    SortSymbol* fp_sym_ = nullptr;
    SortSymbol* finite_field_sym_ = nullptr;

    ApplicationTerm* true_term_ = nullptr;
    ApplicationTerm* false_term_ = nullptr;
    ApplicationTerm* rm_rne_term_ = nullptr;
    ApplicationTerm* rm_rna_term_ = nullptr;
    ApplicationTerm* rm_rtp_term_ = nullptr;
    ApplicationTerm* rm_rtn_term_ = nullptr;
    ApplicationTerm* rm_rtz_term_ = nullptr;
    FunctionSymbol* and_fun_ = nullptr;
    FunctionSymbol* or_fun_ = nullptr;
    FunctionSymbol* not_fun_ = nullptr;
    FunctionSymbol* implies_fun_ = nullptr;
    FunctionSymbol* xor_fun_ = nullptr;
    FunctionSymbol* to_real_fun_ = nullptr;
    FunctionSymbol* to_int_fun_ = nullptr;
    FunctionSymbol* is_int_fun_ = nullptr;

    // Hash-consing intern table for strings
    std::unordered_map<std::string_view, std::string_view, TransparentStringHash, std::equal_to<>> interned_strings_;

    struct DTCtorRef {
        SortSymbol* dt_sym = nullptr;
        size_t ctor_idx = 0;
    };
    struct DTSelRef {
        SortSymbol* dt_sym = nullptr;
        size_t ctor_idx = 0;
        size_t sel_idx = 0;
    };

    // Declared symbols (scoped with push/pop)
    ScopedLinkedHashMap<std::string_view, SortSymbol*> declared_sorts_;
    ScopedLinkedHashMap<std::string_view, FunctionSymbol*> declared_funs_;
    ScopedLinkedHashMap<std::string_view, DTCtorRef> dt_ctors_;
    ScopedLinkedHashMap<std::string_view, DTSelRef> dt_sels_;
    std::vector<FunctionSymbol*> declared_fun_order_;
    std::vector<size_t> declared_fun_order_marks_;
    std::vector<bool> scope_was_global_;
    std::unordered_map<std::string_view, FunFactoryFn> fun_factories_;

    // Hash-consing tables (bucket lists by 32-bit hash)
    std::unordered_map<uint32_t, std::vector<Sort*>> sort_cache_;
    std::unordered_map<uint32_t, std::vector<FunctionSymbol*>> fun_cache_;
    std::unordered_map<uint32_t, std::vector<Term*>> term_cache_;
    std::unordered_map<uint32_t, std::vector<TermVariable*>> tv_cache_;
    std::unordered_map<uint32_t, std::vector<LetTerm*>> let_cache_;
    std::unordered_map<std::string_view, FunctionSymbol*> model_value_cache_;
    std::unordered_map<std::string_view, Sort*> sort_var_cache_;
    std::unordered_map<const FunctionSymbol*, FunctionSymbol*> tc_base_rel_;
    std::unordered_map<std::string_view, FunctionSymbol*, TransparentStringHash, std::equal_to<>> tc_index_aliases_;
    std::vector<FunctionSymbol*> all_funs_;
    std::vector<Sort*> all_sorts_;
};

} // namespace helix
