#pragma once

#include "logic/term.hpp"
#include "logic/theory.hpp"

#include <functional>
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <unordered_map>
#include <vector>

namespace helix::strings {

// Deterministic cached Skolem provider callback matching StringState::get_or_create_skolem.
using SkolemProviderFn = std::function<Term*(
    std::string_view tag,
    std::span<Term* const> key_args,
    Sort* sort)>;

// Result of lazily reducing an extended SMT-LIB 2.6 string operation.
// All generated axioms are strictly quantifier-free and use pure LIA + core string/regex ops,
// relating the target term `t` directly to its arguments and cached Skolems.
struct ReductionResult {
    bool reduced = false;
    Term* target = nullptr;
    std::vector<Term*> axioms;
};

// Staged reduction for recursive string operators (str.from_int, str.to_int,
// str.replace_all, str.replace_re, str.replace_re_all):
// `base_axioms` contain NO recursive self-calls; `reduce_recursive_step(t)` emits
// the guarded recursive unfolding only when `step_guard` is active/true on the trail.
struct StagedReduction {
    bool is_staged = false;
    Term* target = nullptr;
    std::vector<Term*> base_axioms;
    Term* step_guard = nullptr;
};

// Lazy SMT-LIB 2.6 reduction axiom generator for extended string functions & predicates.
// Designed to be invoked on demand by ExtfSolver / CoreSolver via a Skolem callback,
// or standalone (with an internal Skolem cache) for unit testing.
class StringReductions {
public:
    explicit StringReductions(Theory& th, SkolemProviderFn skolem_fn = nullptr);

    void set_skolem_provider(SkolemProviderFn fn) { skolem_fn_ = std::move(fn); }

    // Dispatch reduction by operator name.
    // `polarity` is optional (used for polarity-aware str.contains reduction; std::nullopt
    // emits axioms valid for both polarities).
    ReductionResult reduce(ApplicationTerm* t, std::optional<bool> polarity = std::nullopt);

    // Two-stage reduction for recursive operators (from_int, to_int, replace_all,
    // replace_re, replace_re_all) so ExtfSolver can emit non-recursive base axioms first
    // and only spawn recursive subterms when `step_guard` actually holds.
    StagedReduction reduce_base(ApplicationTerm* t);
    ReductionResult reduce_recursive_step(ApplicationTerm* t);
    static bool is_recursive_op(std::string_view fn_name) noexcept;

    // Individual SMT-LIB 2.6 reductions (all strictly quantifier-free & pure LIA):
    ReductionResult reduce_substr(ApplicationTerm* t);
    ReductionResult reduce_at(ApplicationTerm* t);
    ReductionResult reduce_contains(ApplicationTerm* t, std::optional<bool> polarity = std::nullopt);
    ReductionResult reduce_prefixof(ApplicationTerm* t, std::optional<bool> polarity = std::nullopt);
    ReductionResult reduce_suffixof(ApplicationTerm* t, std::optional<bool> polarity = std::nullopt);
    ReductionResult reduce_indexof(ApplicationTerm* t);
    ReductionResult reduce_replace(ApplicationTerm* t);
    ReductionResult reduce_replace_all(ApplicationTerm* t);
    ReductionResult reduce_replace_re(ApplicationTerm* t);
    ReductionResult reduce_replace_re_all(ApplicationTerm* t);
    ReductionResult reduce_str_lt(ApplicationTerm* t);
    ReductionResult reduce_str_leq(ApplicationTerm* t);
    ReductionResult reduce_to_code(ApplicationTerm* t);
    ReductionResult reduce_from_code(ApplicationTerm* t);
    ReductionResult reduce_is_digit(ApplicationTerm* t);
    ReductionResult reduce_to_int(ApplicationTerm* t);
    ReductionResult reduce_from_int(ApplicationTerm* t);

    // Returns true if `fn_name` is a reducible extended string op/predicate.
    static bool is_reducible_op(std::string_view fn_name) noexcept;

private:
    struct LocalSkolemKey {
        std::string tag;
        std::vector<Term*> args;
        Sort* sort = nullptr;
        bool operator==(const LocalSkolemKey& o) const noexcept {
            return sort == o.sort && tag == o.tag && args == o.args;
        }
    };
    struct LocalSkolemKeyHash {
        size_t operator()(const LocalSkolemKey& k) const noexcept {
            size_t h = std::hash<std::string>{}(k.tag);
            h ^= std::hash<const void*>{}(k.sort) + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
            for (Term* a : k.args) {
                h ^= static_cast<size_t>(a ? a->hash_code() : 0u) + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
            }
            return h;
        }
    };

    Term* mk_skolem(std::string_view tag, std::span<Term* const> key_args, Sort* sort);
    Term* mk_empty() const;
    Term* mk_int(int64_t v) const;
    Term* mk_len(Term* s) const;
    Term* mk_concat(std::span<Term* const> parts) const;
    Term* mk_concat(Term* a, Term* b) const;
    Term* mk_concat(Term* a, Term* b, Term* c) const;
    Term* mk_substr(Term* s, Term* i, Term* n) const;
    Term* mk_contains(Term* s, Term* sub) const;
    Term* mk_prefixof(Term* p, Term* s) const;
    Term* mk_to_code(Term* s) const;
    Term* mk_from_code(Term* n) const;
    Term* mk_to_int(Term* s) const;
    Term* mk_from_int(Term* n) const;
    Term* mk_in_re(Term* s, Term* r) const;
    Term* mk_to_re(Term* s) const;
    Term* mk_add(Term* a, Term* b) const;
    Term* mk_sub(Term* a, Term* b) const;
    Term* mk_mul(Term* a, Term* b) const;
    Term* mk_le(Term* a, Term* b) const;
    Term* mk_lt(Term* a, Term* b) const;
    Term* mk_ge(Term* a, Term* b) const;
    Term* mk_gt(Term* a, Term* b) const;

    ReductionResult reduce_str_cmp_impl(ApplicationTerm* t, bool strict);

    Theory& th_;
    SkolemProviderFn skolem_fn_;
    std::unordered_map<LocalSkolemKey, Term*, LocalSkolemKeyHash> local_skolems_;
};

} // namespace helix::strings
