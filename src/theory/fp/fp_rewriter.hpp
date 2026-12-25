#pragma once

#include "logic/rational.hpp"
#include "logic/term.hpp"
#include "logic/theory.hpp"
#include "theory/fp/fp_value.hpp"

#include <optional>
#include <span>
#include <unordered_map>

namespace helix::fp {

// Evaluate a Real/Int ground constant expression (numerals, decimals, -, +, *, /,
// to_real, to_int, abs, constant fp.to_real, constant ite, let, define-fun) into an exact Rational.
// Returns false if the term is symbolic, divides by zero, or involves unspecified fp.to_real.
bool eval_const_rational(const Term* t, Rational& out);
bool eval_const_rational(const Term* t, Rational& out,
                         const std::unordered_map<const TermVariable*, Rational>& env);
bool eval_const_rational(const Term* t, Rational& out,
                         const std::unordered_map<TermVariable*, Term*>& term_env);

struct PureBvFpScanResult {
    bool supported = true;
    bool saw_bv_or_fp = false;
    bool saw_quant = false;
};

// Inspect `roots` (assertions + assumptions) to determine whether all sorts and operators
// fit within the pure BV/FP/RM/Array/UF fragment (allowing constant Real/Int expressions,
// including via `let` and `define-fun`, solely as the numeric operand of `(_ to_fp eb sb)`).
PureBvFpScanResult scan_pure_bv_fp(std::span<Term* const> roots_a,
                                   std::span<Term* const> roots_b,
                                   bool allow_quant,
                                   bool allow_lambda);

// Extract FpValue from a ConstantTerm of FloatingPoint sort without dummy construction.
std::optional<FpValue> try_get_fp_constant(const Term* t);

// Legacy out-parameter wrapper around try_get_fp_constant.
bool get_fp_constant(const Term* t, FpValue& out);

// Create a Theory ConstantTerm from an FpValue.
Term* mk_fp_constant(Theory& th, const FpValue& v);

// Check if `name` is any built-in floating-point operator or predicate.
bool is_fp_operator_name(std::string_view name) noexcept;

// Rewrite a floating-point application `(fn args...)` whose arguments are already
// rewritten. Returns nullptr if `fn` is not a floating-point built-in operator.
// Preserves partiality: never constant-folds unspecified fp.min/fp.max(+0,-0) or
// unspecified fp.to_sbv/fp.to_ubv.
Term* rewrite_fp_app(Theory& th, FunctionSymbol* fn, std::span<Term* const> args);

// Rewrite `(= a b)` where `a` and `b` have FloatingPoint or RoundingMode sort.
// Returns nullptr if no FP-specific simplification applies.
Term* rewrite_fp_eq(Theory& th, Term* a, Term* b);

} // namespace helix::fp
