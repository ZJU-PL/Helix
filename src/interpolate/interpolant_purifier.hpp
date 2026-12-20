#pragma once

#include "logic/term.hpp"
#include "logic/theory.hpp"

#include <functional>
#include <unordered_map>

namespace smtinterpol {

// Replaces every occurrence of a non-AB-shared subterm in an interpolant with a
// deterministic fresh purification variable (modeled after InterpolantPurifier.java).
class InterpolantPurifier {
public:
    using IsSymbolSharedFn = std::function<bool(FunctionSymbol*)>;

    explicit InterpolantPurifier(Theory& th);

    Term* purify(Term* interpolant, const IsSymbolSharedFn& is_shared);

    const std::unordered_map<Term*, TermVariable*, TermPtrHash, TermPtrEq>&
    purification_map() const noexcept { return term_to_var_; }

    TermVariable* get_or_create_var(Term* local_term);

private:
    Theory& th_;
    uint32_t next_id_ = 0;
    std::unordered_map<Term*, TermVariable*, TermPtrHash, TermPtrEq> term_to_var_;
};

} // namespace smtinterpol
