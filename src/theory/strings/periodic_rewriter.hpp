#pragma once

#include "theory/strings/string_state.hpp"
#include "theory/strings/unicode_string.hpp"

#include <optional>
#include <unordered_map>
#include <vector>

namespace helix::strings {

// Ostrich 2026 Periodic Rewriter (gated by :strings-periodic).
//
// Infers primitive periodic roots p (non-empty primitive UString such that
// x in p*) with exact true DPLL Literal explanations for String equivalence
// classes from:
//   1. Non-empty string constants in EQCs (minimal primitive period via KMP),
//   2. Positive regular-expression memberships x in R where L(R) <= p*,
//   3. Concatenation closure x = y1 ++ ... ++ yk where all non-empty yi share p,
//   4. Lyndon-Schutzenberger commutation x ++ w = w ++ x with w in p+.
//
// When two String terms x, y share the same primitive root p (including "" in p*),
// collapses divergent negative string constraints into pure LIA length constraints:
//   - ~(str.contains x y)  =>  (str.len x) < (str.len y)
//   - ~(str.prefixof x y)  =>  (str.len x) > (str.len y)
//   - ~(str.suffixof x y)  =>  (str.len x) > (str.len y)
//   - x != y               =>  (str.len x) != (str.len y)
//
// Also detects Fine-Wilf root conflicts (x in p* /\ x in q* with p != q => x = "").
class PeriodicRewriter {
public:
    enum class RePeriodicKind : uint8_t {
        Unknown = 0,
        EmptyLang, // L(R) = {}
        EpsOnly,   // L(R) = {""}
        Periodic,  // L(R) <= p* for primitive non-empty root
    };

    struct RePeriodicResult {
        RePeriodicKind kind = RePeriodicKind::Unknown;
        UString root;
        bool must_be_nonempty = false;
    };

    explicit PeriodicRewriter(StringState& state);

    // Main entry point called from StringTheory::final_check().
    // Returns a theory conflict Clause* if a contradiction is found, or nullptr
    // (having possibly emitted sound LIA/equality lemmas via StringState).
    Clause* check_periodic();

    // Compute the unique primitive root p of a non-empty word w (w = p^k, k >= 1).
    // Returns empty UString for empty input.
    static UString compute_primitive_root(const UString& w);

    // Syntactically determine if a RegLan SMT-LIB term R satisfies L(R) <= p*.
    static RePeriodicResult analyze_regex(const Term* re_term);

private:
    struct EqcRoot {
        UString root;
        std::vector<Literal> exp;          // Proves rep in root*
        bool is_nonempty = false;
        std::vector<Literal> nonempty_exp; // Proves rep != "" (valid iff is_nonempty)
    };

    using RegexCache = std::unordered_map<const Term*, RePeriodicResult>;
    static RePeriodicResult analyze_regex_impl(const Term* re_term, RegexCache& cache, uint32_t depth);
    static std::optional<UString> try_extract_const_regex(const Term* re_term, uint32_t depth);

    static void dedup_lits(std::vector<Literal>& lits);
    static void append_lits(std::vector<Literal>& dst, const std::vector<Literal>& src);

    bool add_root(CCTerm* rep,
                  const UString& root,
                  std::vector<Literal> exp,
                  bool nonempty,
                  std::vector<Literal> nonempty_exp,
                  CCTerm* empty_cc,
                  std::unordered_map<CCTerm*, EqcRoot>& roots,
                  Clause*& out_conflict);

    enum class LenRel : uint8_t {
        Unknown = 0,
        Less,      // provably len(short) < len(long)
        GreaterEq, // provably len(short) >= len(long)
    };

    LenRel check_len_rel_linar(CCTerm* short_cc,
                               CCTerm* long_cc,
                               Term* short_t,
                               Term* long_t,
                               std::vector<Literal>& out_reasons) const;

    bool have_same_root(CCTerm* a,
                        CCTerm* b,
                        const std::unordered_map<CCTerm*, EqcRoot>& roots,
                        std::vector<Literal>& out_exp) const;

    StringState& state_;
};

} // namespace helix::strings
