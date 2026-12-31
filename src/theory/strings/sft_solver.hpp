#pragma once

#include "theory/strings/string_state.hpp"
#include "theory/strings/symbolic_derive.hpp"
#include "theory/strings/unicode_string.hpp"

#include <cstdint>
#include <unordered_set>
#include <utility>
#include <vector>

namespace helix::strings {

class RegExpSolver;

// Exact deterministic Symbolic Finite Transducer (SFT) for:
//   - str.replace_all(s, from, to)        (leftmost non-overlapping, |from| >= 1)
//   - str.replace(s, from, to)            (leftmost single occurrence, |from| >= 1)
//   - str.replace_re_all(s, r, to)        (when r \ {""} is empty, singleton, or 1-char class)
//   - str.replace_re(s, r, to)            (when r is empty, singleton, or 1-char class)
// Supports full Unicode [0, 0x2FFFF] via at most |from| + 1 symbolic transitions per state
// (explicit failure-chain CharSets + one catch-all echo transition).
class KmpSft {
public:
    struct ExplicitTrans {
        CharSet chars;
        UString emit;
        uint32_t next_state = 0;
    };

    struct State {
        std::vector<ExplicitTrans> explicit_trans;
        CharSet catchall_chars; // complement of all `explicit_trans` chars
        UString catchall_emit;  // buffered prefix flushed before echoing input char
        uint32_t catchall_next = 0;
        UString flush_eof;      // buffered prefix flushed at end-of-string
    };

    struct PreimageResult {
        enum class Status : uint8_t {
            Empty = 0,    // Proven T^{-1}(target_re) is empty
            NonEmpty = 1, // Reachable accepting state found (regex set if extracted)
            Unknown = 2,  // Product state / derivative budget exceeded
        };

        Status status = Status::Unknown;
        ReId regex = kInvalidRe; // Extracted exact pre-image regex (when trimmed NFA is small)
        uint32_t product_states = 0;
    };

    KmpSft(const UString& from, const UString& to, bool replace_all);

    // Exact 1-character-class SFT for str.replace_re[_all](s, cs, to).
    // Empty `cs` produces the identity transducer (handles r == re.none / replace_re_all("")).
    KmpSft(const CharSet& single_char_class, const UString& to, bool replace_all);

    const std::vector<State>& states() const noexcept { return states_; }
    size_t num_states() const noexcept { return states_.size(); }
    bool is_replace_all() const noexcept { return replace_all_; }

    // Reference execution on a concrete string (used for unit verification).
    UString run(const UString& input) const;

    // Exact symbolic pre-image T^{-1}(target_re) computed via product construction
    // with SymbolicDerive. Returns Empty iff no accepting product state is reachable;
    // when the trimmed co-reachable NFA has at most `max_extract_states` states and
    // state elimination stays within `max_re_nodes`, populates `result.regex`.
    PreimageResult preimage(SymbolicDerive& derive,
                            ReId target_re,
                            uint32_t max_product_states = 1024,
                            uint32_t max_extract_states = 20,
                            uint32_t max_re_nodes = 128) const;

private:
    bool replace_all_ = true;
    std::vector<State> states_;
};

// Lightweight SFT pre-image solver for:
//   - constant-pattern str.replace_all and str.replace (any |from| >= 1, any const `to`)
//   - ground-regex str.replace_re_all and str.replace_re (Phase 2-lite: empty regex,
//     nullable replace_re, singleton string, or single-character class L(r) <= Sigma^1)
//
// Operates at Step 0 (pristine EQCs) and Step 11b (before tier-7 recursive unfolding):
//   - Intersects output EQC constant equality and ground regex memberships (positive &
//     negative via Comp) into target ReId `R_out`.
//   - Computes exact inverse image T^{-1}(R_out) backwards along chains.
//   - Emits immediate conflict clauses when T^{-1}(R_out) or R_in \cap T^{-1}(R_out) is empty.
//   - Propagates singleton witnesses (`x = w`) or compact `(str.in_re x inv_re)` lemmas.
class SftSolver {
public:
    SftSolver(StringState& state, RegExpSolver& regexp);

    // Fast O(N) check whether any str.replace / str.replace_all term is registered.
    bool has_replace_ops() const;

    // Run SFT pre-image checks on the current trail.
    Clause* check_sft();

    void backtrack_all() { clear_caches(); }
    void push() {}
    void pop() { clear_caches(); }
    void reset_check_sat_counters() noexcept { clear_caches(); }

private:
    struct SftEdge {
        enum class Kind : uint8_t {
            Pattern = 0,        // KmpSft(from_str, to_str, replace_all)
            SingleChar = 1,     // KmpSft(char_class, to_str, replace_all) (empty cs = identity)
            PrependConst = 2,   // x |-> to_str ++ x (nullable str.replace_re)
        };
        CCAppTerm* app = nullptr;       // str.replace* application
        CCTerm* src = nullptr;          // input string arg
        Kind kind = Kind::Pattern;
        UString from_str;               // Pattern: non-empty constant pattern
        CharSet char_class;             // SingleChar: exact 1-char class (empty = identity)
        UString to_str;                 // constant replacement (may be empty)
        bool replace_all = true;        // true: *_all, false: single occurrence
        bool from_replace_all_op = false; // true iff original op is str.replace_all (for MorphismSolver skip)
        std::vector<Literal> const_exp; // explanations for from/to constants
    };

    // If L(r) is a non-empty subset of Sigma^1 (all strings of length exactly 1),
    // returns true and writes its exact CharSet to `out_cs`.
    static bool extract_single_char_class(SymbolicDerive& derive, ReId r, CharSet& out_cs);

    struct PairHash {
        size_t operator()(const std::pair<Term*, uint64_t>& p) const noexcept {
            size_t h = reinterpret_cast<uintptr_t>(p.first);
            h ^= static_cast<size_t>(p.second) + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
            return h;
        }
    };

    void clear_caches() noexcept {
        emitted_re_.clear();
        emitted_eq_.clear();
    }

    static void dedup_lits(std::vector<Literal>& lits);
    static void append_lits(std::vector<Literal>& dst, const std::vector<Literal>& src);

    // Returns combined ground regex for `eqc_rep` (const equality and/or active ground
    // memberships), appending exact explanations to `out_exp`. Returns kReAll if unconstrained,
    // kInvalidRe if any membership is non-ground.
    bool collect_eqc_constraint(CCTerm* eqc_rep, ReId& out_re, std::vector<Literal>& out_exp,
                                bool& out_has_const, bool& out_has_mem);

    // Estimates AST node count of `re` up to `limit + 1`.
    static uint32_t estimate_re_nodes(const SymbolicDerive& derive, ReId r, uint32_t limit);

    StringState& state_;
    RegExpSolver& regexp_;
    std::unordered_set<std::pair<Term*, uint64_t>, PairHash> emitted_re_;
    std::unordered_set<std::pair<Term*, uint64_t>, PairHash> emitted_eq_;
};

} // namespace helix::strings
