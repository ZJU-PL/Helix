#pragma once

#include "dpll/dpll_atom.hpp"
#include "theory/strings/regex_length_abs.hpp"
#include "theory/strings/string_state.hpp"
#include "theory/strings/symbolic_derive.hpp"

#include <optional>
#include <vector>

namespace helix::strings {

// Regular expression solver (cvc5 RegExpSolver + RegExpEntail + Z3 2026 SymbolicDerive
// + Ostrich 2026 RegexLengthAbs).
class RegExpSolver {
public:
    explicit RegExpSolver(StringState& state);

    // Eager membership checks (called before CoreSolver::check_normal_forms_eq):
    //   - Constant EQC evaluation via SymbolicDerive::matches
    //   - Syntactic entailment (regexp_entail) & ground inclusion conflicts
    //   - Pairwise & full EQC intersection emptiness conflicts
    //   - Singleton-string regex propagation (e.g. x in "abc" => x = "abc")
    //   - Ostrich RegexLengthAbs narrow-range & semilinear LIA lemmas
    //   - RegLan-sorted equality / disequality checks via SymbolicDerive::check_equiv / is_empty
    Clause* check_memberships_eager();

    // Checks RegLan-sorted equalities/disequalities in CClosure (e.g. (= (re.inter R1 R2) re.none)).
    // Uses SymbolicDerive::is_empty / check_equiv; sets incomplete on undecidable symbolic/budget-exceeded pairs.
    Clause* check_reglan_equalities();

    // Full membership checks (called after CoreSolver NormalFormsEq/Deq & ExtfReduction):
    //   - Evaluate / advance memberships over CoreSolver normal forms (empty NF,
    //     constant-prefix derivative advancement, symbolic regex NF substitution,
    //     simple_regexp_consume)
    //   - Fold negative ~(x in R) via Comp(R)
    //   - Sound leaf-variable witness shortcut avoiding unnecessary star-unrolling
    //   - Model-length mismatch blocking lemmas
    //   - Depth-fair symbolic-derivative lazy unfolding
    Clause* check_memberships();

    // Accessors for StringTheory / StringModelBuilder
    SymbolicDerive& derive() noexcept { return derive_; }
    const SymbolicDerive& derive() const noexcept { return derive_; }
    RegexLengthAbs& length_abs() noexcept { return len_abs_; }

    // Returns the intersected ground ReId for all active memberships on `eqc_rep`
    // (folding negative memberships via Comp). Returns kReAll if none, kInvalidRe
    // if any active membership on `eqc_rep` cannot be compiled to a ground ReId.
    ReId get_eqc_ground_regex(CCTerm* eqc_rep);

    // Same as get_eqc_ground_regex(), but also appends each membership literal,
    // EQC-equality explanation (m.str_term == eqc_rep), and regex-resolution
    // explanation to `out_exp`.
    ReId get_eqc_ground_regex_with_exp(CCTerm* eqc_rep, std::vector<Literal>& out_exp);

    // Direct callback matching StringModelBuilder::RegexWitnessFn:
    // intersects `memberships` (resolving constant/NF regexes & folding negative polarity via Comp)
    // and synthesizes a concrete UString witness of optional `exact_len` avoiding `forbidden`.
    std::optional<UString> synthesize_witness(
        const std::vector<ActiveMembership>& memberships,
        std::optional<size_t> exact_len,
        const std::unordered_set<UString, UStringHash>& forbidden);

    // ---- Syntactic Regular Expression Entailment (cvc5 RegExpEntail) ----
    // Sound syntactic check: returns true if L(r_sub) <= L(r_sup) can be proved
    // structurally (works even for non-ground / symbolic regex terms).
    static bool syntactic_includes(Term* r_sup, Term* r_sub);

    // Sound syntactic nullability check (works on non-ground regexes where decidable).
    static std::optional<bool> syntactic_nullable(Term* r);

    // cvc5-style prefix/suffix consumption of string concat components against
    // regex concat components. Returns false iff an immediate mismatch is proved.
    static bool simple_regexp_consume(std::vector<Term*>& str_parts,
                                      std::vector<Term*>& re_parts,
                                      int dir = -1);

private:
    struct CompiledMem {
        const ActiveMembership* mem = nullptr;
        Term* resolved_re = nullptr;
        ReId raw_rid = kInvalidRe;  // compiled rid of resolved_re (ignoring polarity)
        ReId eff_rid = kInvalidRe;  // polarity ? raw_rid : mk_comp(raw_rid)
        std::vector<Literal> re_exp;
    };

    // Polarity-aware reduction key helpers for ActiveMembership.
    Term* mem_red_key(const ActiveMembership& m) { return state_.mem_red_key(m); }
    bool is_mem_reduced(const ActiveMembership& m) {
        Term* k = mem_red_key(m);
        return state_.is_reduced_global(k) || state_.is_reduced_sat(k);
    }

    // Resolves non-constant string subterms inside str.to_re / re.range AND RegLan EQC
    // variables (e.g. `(= R (re.inter ...))`) using known CClosure equalities / normal forms.
    Term* resolve_regex_term(Term* r, std::vector<Literal>& out_exp, bool use_nf);
    Term* resolve_regex_term_rec(Term* r, std::vector<Literal>& out_exp, bool use_nf,
                                 std::unordered_set<CCTerm*>& visiting_reglan,
                                 uint32_t depth);

    // Builds the LIA codepoint constraint `to_code(ch_term) in cs` (with explicit [0, kMaxCodePoint] bounds).
    Term* mk_charset_constraint(Term* ch_term, const CharSet& cs);

    // Unfolds an EQC's intersected ground regex `r_all` via symbolic derivative transitions.
    Clause* unfold_ground_eqc(CCTerm* rep, ReId r_all,
                              const std::vector<Literal>& all_exp,
                              const std::vector<const ActiveMembership*>& to_mark);

    // Structural unfolding fallback for a non-ground / symbolic regex membership.
    Clause* unfold_symbolic_membership(const ActiveMembership& m,
                                       Term* resolved_re,
                                       const std::vector<Literal>& re_exp);

    // Factor-closed CharClass* projection & generalized concat/NF regex conflict check:
    //   - Projects positive `x in C*` down to concat/NF components (transitively).
    //   - Computes sound over-approximating language R_nf = R(c_0) ++ ... ++ R(c_{k-1})
    //     for compound concat/NF EQCs and detects immediate conflicts `R_nf & R_eqc = empty`
    //     (including negative inclusion conflicts `R_nf <= R_neg`).
    Clause* check_concat_regex_conflicts(bool use_nf);

    static bool syntactic_includes_rec(Term* r_sup, Term* r_sub, uint32_t depth);

    StringState& state_;
    SymbolicDerive derive_;
    RegexLengthAbs len_abs_;
};

} // namespace helix::strings
