#pragma once

#include "logic/bigint.hpp"
#include "logic/term.hpp"
#include "logic/theory.hpp"
#include "theory/strings/unicode_string.hpp"

#include <functional>
#include <optional>
#include <span>
#include <string_view>
#include <unordered_map>
#include <vector>

namespace helix::strings {

// Optional ground regex membership oracle:
// given concrete UString s and RegLan Term* r, returns std::optional<bool>
// (std::nullopt if r cannot be evaluated, e.g. contains symbolic string variables).
// Allows SymbolicDerive::matches to be plugged in without circular dependency.
using RegexMatchFn = std::function<std::optional<bool>(const UString&, Term*)>;

class StringRewriter {
public:
    explicit StringRewriter(Theory& th, RegexMatchFn re_match = nullptr);

    Theory& th() noexcept { return th_; }
    const Theory& th() const noexcept { return th_; }

    void set_regex_matcher(RegexMatchFn fn) { re_match_ = std::move(fn); }
    const RegexMatchFn& regex_matcher() const noexcept { return re_match_; }

    // Full bottom-up fixed-point rewrite:
    // - normalizes legacy aliases (str.in.re, str.to.re, str.to.int, int.to.str, re.nostr)
    // - evaluates ground constant expressions
    // - applies algebraic/structural string & equality rewrites
    // - normalizes RegLan terms to ACI canonical form
    Term* rewrite(Term* t);

    // Single-node head rewrite assuming children are already normalized.
    Term* rewrite_head(Term* t);

    // Rewrite a RegLan term to ACI canonical form.
    Term* rewrite_regex(Term* r);

    // Normalize legacy SMT-LIB aliases to SMT-LIB 2.6 canonical operators.
    Term* normalize_legacy_alias(Term* t);

    // Complete ground constant evaluator for SMT-LIB 2.6 string/regex operations.
    // Returns a constant Term* (ConstantTerm*, true_term, or false_term) if the
    // application is fully ground and evaluable, or nullptr otherwise.
    Term* eval_ground(const ApplicationTerm* app) const;
    Term* eval_ground(Term* t) const;

    // Ground regex membership check: uses re_match_ if set, otherwise built-in
    // recursive evaluator for constant SMT-LIB 2.6 regular expressions.
    std::optional<bool> eval_in_re_ground(const UString& s, Term* r) const;

    // Static term inspection & canonicalization helpers.
    static bool is_string_const(const Term* t) noexcept;
    static bool is_empty_string(const Term* t) noexcept;
    static bool extract_string_const(const Term* t, UString& out);
    static bool extract_int_const(const Term* t, BigInt& out);
    static std::string_view canonical_op_name(std::string_view name) noexcept;

    // Flatten a String term into non-empty str.++ components ("" -> empty vector).
    static void flatten_concat(Term* t, std::vector<Term*>& out);

    // Build normalized str.++ from components (drops "", merges adjacent constants).
    Term* mk_concat_norm(std::span<Term* const> parts);

    // Convenience constant builders.
    Term* mk_string(const UString& u) const;
    Term* mk_empty_string() const;
    Term* mk_int(const BigInt& v) const;
    Term* mk_int(int64_t v) const;

private:
    Term* rewrite_rec(Term* t, std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq>& memo);
    Term* rewrite_app_head(ApplicationTerm* app);

    Term* rewrite_concat(ApplicationTerm* app);
    Term* rewrite_len(ApplicationTerm* app);
    Term* rewrite_str_eq(Term* lhs, Term* rhs);
    Term* rewrite_int_eq(Term* lhs, Term* rhs);
    Term* rewrite_arith_cmp(std::string_view op, Term* lhs, Term* rhs);
    Term* rewrite_contains(Term* s, Term* sub);
    Term* rewrite_prefixof(Term* p, Term* s);
    Term* rewrite_suffixof(Term* p, Term* s);
    Term* rewrite_at(Term* s, Term* idx);
    Term* rewrite_substr(Term* s, Term* idx, Term* len);
    Term* rewrite_indexof(Term* s, Term* sub, Term* idx);
    Term* rewrite_replace(Term* s, Term* from, Term* to);
    Term* rewrite_replace_all(Term* s, Term* from, Term* to);
    Term* rewrite_replace_re(Term* s, Term* r, Term* to);
    Term* rewrite_replace_re_all(Term* s, Term* r, Term* to);
    Term* rewrite_str_lt(ApplicationTerm* app);
    Term* rewrite_str_leq(ApplicationTerm* app);
    Term* rewrite_str_cmp_pair(bool strict, Term* a, Term* b);
    Term* rewrite_is_digit(Term* s);
    Term* rewrite_to_code(Term* s);
    Term* rewrite_from_code(Term* n);
    Term* rewrite_to_int(Term* s);
    Term* rewrite_from_int(Term* n);
    Term* rewrite_in_re(Term* s, Term* r);

    // Regex helpers
    Term* mk_re_none() const;
    Term* mk_re_all() const;
    Term* mk_re_allchar() const;
    Term* mk_re_empty_str() const;
    Term* mk_re_to_re(Term* s) const;
    Term* mk_re_concat_norm(std::vector<Term*> parts);
    Term* mk_re_union_norm(std::vector<Term*> parts);
    Term* mk_re_inter_norm(std::vector<Term*> parts);
    Term* mk_re_comp_norm(Term* r);
    Term* mk_re_star_norm(Term* r);
    Term* mk_re_power_norm(Term* r, uint32_t n);
    Term* mk_re_loop_norm(Term* r, uint32_t lo, uint32_t hi);

    static bool is_re_none(const Term* t) noexcept;
    static bool is_re_all(const Term* t) noexcept;
    static bool is_re_allchar(const Term* t) noexcept;
    static bool is_re_empty_str(const Term* t) noexcept;
    static std::optional<bool> eval_regex_nullable(const Term* r);
    std::optional<bool> eval_regex_builtin(const UString& s, const Term* r, uint32_t depth = 0) const;

    // Ground replace_re / replace_re_all using eval_in_re_ground
    Term* eval_replace_re_ground(const UString& s, Term* r, const UString& to) const;
    Term* eval_replace_re_all_ground(const UString& s, Term* r, const UString& to) const;

    Term* mk_int_add(std::span<Term* const> args) const;
    Term* mk_int_le(Term* a, Term* b) const;

    Theory& th_;
    RegexMatchFn re_match_;
};

} // namespace helix::strings
