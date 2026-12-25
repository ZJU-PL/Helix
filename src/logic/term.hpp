#pragma once

#include "logic/bigint.hpp"
#include "logic/function_symbol.hpp"
#include "logic/rational.hpp"
#include "logic/sort.hpp"

#include <cstdint>
#include <span>
#include <string>
#include <string_view>
#include <variant>
#include <vector>

namespace helix {

class TermVariable;
class ApplicationTerm;
class ConstantTerm;
class LetTerm;
class QuantifiedFormula;
class AnnotatedTerm;
class LambdaTerm;
class MatchTerm;

enum class TermKind : uint8_t {
    Application,
    Constant,
    Variable,
    Let,
    Quantified,
    Annotated,
    Lambda,
    Match,
};

struct Annotation {
    std::string_view key;
    // Value can be empty (monostate), string/symbol, Term*, or nested vector of Annotation/values
    struct Value;
    std::variant<std::monostate, std::string_view, Term*, std::vector<std::string_view>, std::vector<Term*>, bool> value;
};

// Base class for all hash-consed, arena-allocated immutable SMT-LIB terms.
// Uses explicit TermKind tag instead of virtual functions / dynamic_cast for speed.
class Term {
public:
    TermKind kind() const noexcept { return kind_; }
    uint32_t id() const noexcept { return id_; }
    uint32_t hash_code() const noexcept { return hash_; }
    Sort* sort() const noexcept { return sort_; }
    Theory* theory() const noexcept { return sort_->theory(); }

    bool is_application() const noexcept { return kind_ == TermKind::Application; }
    bool is_constant() const noexcept { return kind_ == TermKind::Constant; }
    bool is_variable() const noexcept { return kind_ == TermKind::Variable; }
    bool is_let() const noexcept { return kind_ == TermKind::Let; }
    bool is_quantified() const noexcept { return kind_ == TermKind::Quantified; }
    bool is_annotated() const noexcept { return kind_ == TermKind::Annotated; }
    bool is_lambda() const noexcept { return kind_ == TermKind::Lambda; }
    bool is_match() const noexcept { return kind_ == TermKind::Match; }

    inline ApplicationTerm* as_app() noexcept;
    inline const ApplicationTerm* as_app() const noexcept;
    inline ConstantTerm* as_const() noexcept;
    inline const ConstantTerm* as_const() const noexcept;
    inline TermVariable* as_var() noexcept;
    inline const TermVariable* as_var() const noexcept;
    inline LetTerm* as_let() noexcept;
    inline const LetTerm* as_let() const noexcept;
    inline QuantifiedFormula* as_quant() noexcept;
    inline const QuantifiedFormula* as_quant() const noexcept;
    inline AnnotatedTerm* as_annot() noexcept;
    inline const AnnotatedTerm* as_annot() const noexcept;
    inline LambdaTerm* as_lambda() noexcept;
    inline const LambdaTerm* as_lambda() const noexcept;
    inline MatchTerm* as_match() noexcept;
    inline const MatchTerm* as_match() const noexcept;

    std::span<TermVariable* const> free_vars() const;
    void set_free_vars(std::span<TermVariable* const> fv) const noexcept {
        free_vars_ = fv.data();
        num_free_vars_ = static_cast<uint32_t>(fv.size());
        free_vars_computed_ = true;
    }
    bool free_vars_computed() const noexcept { return free_vars_computed_; }

    std::string to_string() const;
    std::string to_string_direct() const;

    mutable int32_t tmp_ctr = 0;

protected:
    Term(TermKind kind, uint32_t id, Sort* sort, uint32_t hash) noexcept
        : kind_(kind), free_vars_computed_(false), id_(id), hash_(hash), sort_(sort) {}

    TermKind kind_;
    mutable bool free_vars_computed_;
    uint32_t id_;
    uint32_t hash_;
    Sort* sort_;
    mutable TermVariable* const* free_vars_ = nullptr;
    mutable uint32_t num_free_vars_ = 0;
};

class ApplicationTerm : public Term {
public:
    ApplicationTerm(uint32_t id, FunctionSymbol* fun, std::span<Term* const> params, uint32_t hash) noexcept
        : Term(TermKind::Application, id, fun->return_sort(), hash),
          fun_(fun), params_(params.data()), num_params_(static_cast<uint32_t>(params.size())) {}

    FunctionSymbol* function() const noexcept { return fun_; }
    std::span<Term* const> parameters() const noexcept { return {params_, num_params_}; }
    uint32_t num_params() const noexcept { return num_params_; }
    Term* param(size_t i) const noexcept { return params_[i]; }

private:
    FunctionSymbol* fun_;
    Term* const* params_;
    uint32_t num_params_;
};

enum class ConstantKind : uint8_t {
    Numeral,       // Rational (integral) or BigInt from parser
    Decimal,       // Rational (exact) + raw string
    RationalVal,   // Rational from model evaluation / solver
    BitVec,        // BigInt value, width in sort
    FloatingPoint, // Canonical IEEE-754 BigInt bit-pattern, (eb, sb) in sort
    FiniteField,   // BigInt value mod p, prime p in sort
    String,        // std::string_view (unquoted content)
};

class ConstantTerm : public Term {
public:
    ConstantTerm(uint32_t id, ConstantKind ckind, Rational rat, std::string_view raw, Sort* sort, uint32_t hash) noexcept
        : Term(TermKind::Constant, id, sort, hash),
          ckind_(ckind), rat_(std::move(rat)), raw_(raw) {}

    ConstantKind const_kind() const noexcept { return ckind_; }
    const Rational& rational() const noexcept { return rat_; }
    std::string_view raw_string() const noexcept { return raw_; }
    BigInt as_bigint() const { return rat_.numerator(); }
    bool is_numeral() const noexcept { return ckind_ == ConstantKind::Numeral; }
    bool is_decimal() const noexcept { return ckind_ == ConstantKind::Decimal; }
    bool is_bitvec() const noexcept { return ckind_ == ConstantKind::BitVec; }
    bool is_fp() const noexcept { return ckind_ == ConstantKind::FloatingPoint; }
    bool is_finite_field() const noexcept { return ckind_ == ConstantKind::FiniteField; }
    bool is_string() const noexcept { return ckind_ == ConstantKind::String; }

private:
    ConstantKind ckind_;
    Rational rat_;
    std::string_view raw_;
};

class TermVariable : public Term {
public:
    TermVariable(uint32_t id, std::string_view name, Sort* sort, uint32_t hash) noexcept
        : Term(TermKind::Variable, id, sort, hash), name_(name) {
        self_ptr_ = this;
        free_vars_ = &self_ptr_;
        num_free_vars_ = 1;
        free_vars_computed_ = true;
    }

    std::string_view name() const noexcept { return name_; }

private:
    std::string_view name_;
    mutable TermVariable* self_ptr_;
};

class LetTerm : public Term {
public:
    LetTerm(uint32_t id, std::span<TermVariable* const> vars,
            std::span<Term* const> values, Term* subterm, uint32_t hash) noexcept
        : Term(TermKind::Let, id, subterm->sort(), hash),
          vars_(vars.data()), values_(values.data()),
          num_vars_(static_cast<uint32_t>(vars.size())), subterm_(subterm) {}

    std::span<TermVariable* const> variables() const noexcept { return {vars_, num_vars_}; }
    std::span<Term* const> values() const noexcept { return {values_, num_vars_}; }
    Term* subterm() const noexcept { return subterm_; }

private:
    TermVariable* const* vars_;
    Term* const* values_;
    uint32_t num_vars_;
    Term* subterm_;
};

class QuantifiedFormula : public Term {
public:
    static constexpr int EXISTS = 0;
    static constexpr int FORALL = 1;

    QuantifiedFormula(uint32_t id, int quantifier, std::span<TermVariable* const> vars,
                      Term* subformula, Sort* bool_sort, uint32_t hash) noexcept
        : Term(TermKind::Quantified, id, bool_sort, hash),
          quantifier_(quantifier), vars_(vars.data()),
          num_vars_(static_cast<uint32_t>(vars.size())), subformula_(subformula) {}

    int quantifier() const noexcept { return quantifier_; }
    bool is_forall() const noexcept { return quantifier_ == FORALL; }
    bool is_exists() const noexcept { return quantifier_ == EXISTS; }
    std::span<TermVariable* const> variables() const noexcept { return {vars_, num_vars_}; }
    Term* subformula() const noexcept { return subformula_; }

private:
    int quantifier_;
    TermVariable* const* vars_;
    uint32_t num_vars_;
    Term* subformula_;
};

class AnnotatedTerm : public Term {
public:
    AnnotatedTerm(uint32_t id, std::span<const Annotation> annots, Term* subterm, uint32_t hash) noexcept
        : Term(TermKind::Annotated, id, subterm->sort(), hash),
          annots_(annots.data()), num_annots_(static_cast<uint32_t>(annots.size())), subterm_(subterm) {}

    std::span<const Annotation> annotations() const noexcept { return {annots_, num_annots_}; }
    Term* subterm() const noexcept { return subterm_; }

private:
    const Annotation* annots_;
    uint32_t num_annots_;
    Term* subterm_;
};

class LambdaTerm : public Term {
public:
    LambdaTerm(uint32_t id, std::span<TermVariable* const> vars,
               Term* subterm, Sort* sort, uint32_t hash) noexcept
        : Term(TermKind::Lambda, id, sort, hash),
          vars_(vars.data()), num_vars_(static_cast<uint32_t>(vars.size())), subterm_(subterm) {}

    std::span<TermVariable* const> variables() const noexcept { return {vars_, num_vars_}; }
    Term* subterm() const noexcept { return subterm_; }

private:
    TermVariable* const* vars_;
    uint32_t num_vars_;
    Term* subterm_;
};

class MatchTerm : public Term {
public:
    struct Case {
        FunctionSymbol* constructor = nullptr; // nullptr for default/var pattern
        std::vector<TermVariable*> vars;
        Term* body = nullptr;
    };

    MatchTerm(uint32_t id, Term* data_term, std::span<const Case> cases, Sort* sort, uint32_t hash) noexcept
        : Term(TermKind::Match, id, sort, hash),
          data_term_(data_term), cases_(cases.data()), num_cases_(static_cast<uint32_t>(cases.size())) {}

    Term* data_term() const noexcept { return data_term_; }
    std::span<const Case> cases() const noexcept { return {cases_, num_cases_}; }

private:
    Term* data_term_;
    const Case* cases_;
    uint32_t num_cases_;
};

inline ApplicationTerm* Term::as_app() noexcept { return static_cast<ApplicationTerm*>(this); }
inline const ApplicationTerm* Term::as_app() const noexcept { return static_cast<const ApplicationTerm*>(this); }
inline ConstantTerm* Term::as_const() noexcept { return static_cast<ConstantTerm*>(this); }
inline const ConstantTerm* Term::as_const() const noexcept { return static_cast<const ConstantTerm*>(this); }
inline TermVariable* Term::as_var() noexcept { return static_cast<TermVariable*>(this); }
inline const TermVariable* Term::as_var() const noexcept { return static_cast<const TermVariable*>(this); }
inline LetTerm* Term::as_let() noexcept { return static_cast<LetTerm*>(this); }
inline const LetTerm* Term::as_let() const noexcept { return static_cast<const LetTerm*>(this); }
inline QuantifiedFormula* Term::as_quant() noexcept { return static_cast<QuantifiedFormula*>(this); }
inline const QuantifiedFormula* Term::as_quant() const noexcept { return static_cast<const QuantifiedFormula*>(this); }
inline AnnotatedTerm* Term::as_annot() noexcept { return static_cast<AnnotatedTerm*>(this); }
inline const AnnotatedTerm* Term::as_annot() const noexcept { return static_cast<const AnnotatedTerm*>(this); }
inline LambdaTerm* Term::as_lambda() noexcept { return static_cast<LambdaTerm*>(this); }
inline const LambdaTerm* Term::as_lambda() const noexcept { return static_cast<const LambdaTerm*>(this); }
inline MatchTerm* Term::as_match() noexcept { return static_cast<MatchTerm*>(this); }
inline const MatchTerm* Term::as_match() const noexcept { return static_cast<const MatchTerm*>(this); }

struct TermPtrHash {
    size_t operator()(const Term* t) const noexcept {
        return t ? static_cast<size_t>(t->hash_code()) : 0;
    }
};

struct TermPtrEq {
    bool operator()(const Term* a, const Term* b) const noexcept {
        return a == b;
    }
};

} // namespace helix
