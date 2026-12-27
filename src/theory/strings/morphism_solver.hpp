#pragma once

#include "theory/strings/string_state.hpp"
#include "theory/strings/unicode_string.hpp"

#include <cstdint>
#include <unordered_map>
#include <vector>

namespace helix::strings {

// General solver for chains of single-character-key str.replace_all applications:
//   1. Exact length preservation across equal-length constant replace_all chains.
//   2. Exact positional CharSet pre-image propagation for 1-char replace_all chains
//      whose output EQC equals a constant (solves RNA-style inverse chains in O(L)).
//   3. Exact str.at(chain(x), i) character-map projection for 1-char replace_all chains
//      (solves transducer-plus Duality / Equivalence chains without recursive unfolding).
//   4. Exact homomorphism-equality solver h_1(x) = h_2(x) over finite alphabets x in Sigma+
//      (bidirectional BFS + A* search with exact UNSAT filters and tautology-guided SAT
//       witnesses; solves PCP-string and morphism-equivalence constraints soundly).
class MorphismSolver {
public:
    explicit MorphismSolver(StringState& state);

    // Fast O(N) check whether any str.replace_all application is registered.
    bool has_replace_all() const;

    // Run all morphism/pre-image checks on the current trail.
    // Returns a conflict clause if an exact contradiction is derived; otherwise may emit
    // sound unit lemmas or tautology witness splits via StringState.
    Clause* check_morphisms();

    void backtrack_all() { witness_budget_.clear(); }
    void push() {}
    void pop() { witness_budget_.clear(); }

private:
    struct ReplaceAllEdge {
        CCAppTerm* app = nullptr;       // str.replace_all(src, from, to)
        CCTerm* src = nullptr;          // input string arg
        uint32_t from_cp = 0;           // single-codepoint constant `from`
        UString to_str;                 // constant `to` (any length)
        bool is_char_map = false;       // true iff to_str.size() == 1
        std::vector<Literal> const_exp; // explanations for from/to constant values
    };

    struct EqualLenEdge {
        CCAppTerm* app = nullptr;
        CCTerm* src = nullptr;
        std::vector<Literal> const_exp;
    };

    struct PcpTile {
        uint32_t sym = 0;
        UString top;
        UString bot;
    };

    enum class PcpStatus : uint8_t { Unknown, Sat, Unsat };
    struct PcpResult {
        PcpStatus status = PcpStatus::Unknown;
        UString witness;
    };

    static void dedup_lits(std::vector<Literal>& lits);
    static void append_lits(std::vector<Literal>& dst, const std::vector<Literal>& src);
    static uint32_t pick_nice_char(const CharSet& cs);

    // Emit a 100% sound tautology split `(= target w) \/ (not (= target w))`
    // and suggest `(= target w)` as the next DPLL decision literal (capped per target).
    bool emit_tautology_witness(Term* target, const UString& w);

    // Check equal-length chain length propagation: len(E_top) == len(E_base).
    Clause* check_equal_len_chains(const std::vector<EqualLenEdge>& eq_edges);

    // Check 1-char replace_all pre-images when output EQC has a concrete constant value.
    Clause* check_char_map_preimages(
        const std::unordered_map<CCTerm*, std::vector<ReplaceAllEdge>>& by_rep);

    // Check position-wise str.at(chain(base), idx) projection for 1-char replace_all chains.
    Clause* check_char_map_at_projections(
        const std::unordered_map<CCTerm*, std::vector<ReplaceAllEdge>>& by_rep);

    // Check homomorphism equalities h_1(X) = h_2(X) over finite-alphabet X in Sigma+.
    Clause* check_homomorphism_equalities(
        const std::unordered_map<CCTerm*, std::vector<ReplaceAllEdge>>& by_rep);

    // Extract finite alphabet `Sigma` from an active membership `X in (re.+ / re.* union_of_chars)`.
    bool extract_finite_alphabet(CCTerm* root_rep,
                                 std::vector<uint32_t>& out_syms,
                                 bool& out_nonempty,
                                 CCTerm*& out_str_term,
                                 Literal& out_mem_lit) const;

    // Solve finite-alphabet homomorphism equality h_1(x) = h_2(x), x in Sigma+ (or Sigma*).
    static PcpResult solve_homomorphism_eq(const std::vector<PcpTile>& tiles, bool nonempty);

    StringState& state_;
    std::unordered_map<Term*, uint32_t, TermPtrHash, TermPtrEq> witness_budget_;
};

} // namespace helix::strings
