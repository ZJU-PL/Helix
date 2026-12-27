#pragma once

#include "logic/term.hpp"
#include "logic/theory.hpp"
#include "theory/strings/unicode_string.hpp"

#include <cstddef>
#include <cstdint>
#include <memory>
#include <optional>
#include <span>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace helix::strings {

// Compact hash-consed regular expression identifier (Z3 2026 symbolic derivative IR).
using ReId = uint32_t;

inline constexpr ReId kInvalidRe = 0xFFFFFFFFu;
inline constexpr ReId kReNone    = 0u; // re.none (empty language)
inline constexpr ReId kReEps     = 1u; // str.to_re("") (singleton empty string)
inline constexpr ReId kReAllChar = 2u; // re.allchar (any single code point in [0, 0x2FFFF])
inline constexpr ReId kReAll     = 3u; // re.all (Sigma*)

enum class ReKind : uint8_t {
    None,
    Eps,
    CharClass, // non-empty CharSet over [0, kMaxCodePoint]
    Concat,    // right-associated binary concatenation (a is never Concat)
    Union,     // ACI-canonical sorted deduplicated union (>= 2 children)
    Inter,     // ACI-canonical sorted deduplicated intersection (>= 2 children)
    Comp,      // complement (~a), NNF-pushed through Union/Inter
    Star,      // Kleene star (a*)
    Loop,      // bounded repetition a{lo, hi} with hi >= lo, hi >= 1
};

struct ReNode {
    ReKind kind = ReKind::None;
    bool nullable = false;
    ReId a = kInvalidRe;      // left/child for Concat/Comp/Star/Loop
    ReId b = kInvalidRe;      // right for Concat
    uint32_t lo = 0;          // Loop lower bound
    uint32_t hi = 0;          // Loop upper bound
    CharSet chars;            // CharClass payload
    std::vector<ReId> kids;   // Union/Inter sorted children
    uint64_t hash = 0;
};

// One symbolic derivative transition: any code point in `chars` moves to `target`.
struct ReTransition {
    CharSet chars;
    ReId target = kReNone;
};

using ReTransitionList = std::vector<ReTransition>;
using ReTransitionListPtr = std::shared_ptr<const ReTransitionList>;

struct WitnessResult {
    enum class Status : uint8_t {
        Found,     // `witness` satisfies L(r), exact_len (if any), and avoids `forbidden`
        NoWitness, // Proven that no such string exists
        Unknown,   // State/step budget exceeded
    };

    Status status = Status::Unknown;
    UString witness;

    bool found() const noexcept { return status == Status::Found; }
    bool impossible() const noexcept { return status == Status::NoWitness; }
};

// Hash-consed, ACI-canonical symbolic derivative engine for SMT-LIB 2.6 regular expressions
// over the full Unicode alphabet [0, 0x2FFFF].
class SymbolicDerive {
public:
    static constexpr size_t kDefaultMaxTransCache = 65536;
    static constexpr size_t kDefaultMaxEmptyCache = 65536;

    SymbolicDerive();

    // ---- Smart Constructors (hash-consed, ACI-canonical) ----
    ReId mk_none() const noexcept { return kReNone; }
    ReId mk_eps() const noexcept { return kReEps; }
    ReId mk_allchar() const noexcept { return kReAllChar; }
    ReId mk_all() const noexcept { return kReAll; }

    ReId mk_char_class(const CharSet& cs);
    ReId mk_char(uint32_t cp);
    ReId mk_range(uint32_t lo, uint32_t hi);
    ReId mk_string(const UString& s);
    ReId mk_concat(ReId a, ReId b);
    ReId mk_concat(std::span<const ReId> parts);
    ReId mk_union(ReId a, ReId b);
    ReId mk_union(std::span<const ReId> parts);
    ReId mk_inter(ReId a, ReId b);
    ReId mk_inter(std::span<const ReId> parts);
    ReId mk_comp(ReId a);
    ReId mk_diff(ReId a, ReId b);
    ReId mk_star(ReId a);
    ReId mk_plus(ReId a);
    ReId mk_opt(ReId a);
    ReId mk_loop(ReId a, uint32_t lo, uint32_t hi);

    // ---- SMT-LIB Term* <-> ReId Conversion ----
    // Compiles a ground SMT-LIB RegLan Term* into ReId.
    // Supports str.to_re, re.none, re.all, re.allchar, re.++, re.union, re.inter,
    // re.diff, re.*, re.+, re.opt, re.comp, re.range, (_ re.^ n), (_ re.loop n m),
    // and legacy aliases (str.to.re, re.nostr).
    // Returns kInvalidRe if the term contains non-constant string/regex subterms or unsupported ops.
    ReId compile(Term* re_term);

    // Converts a ReId back into an SMT-LIB 2.6 RegLan Term* (for unfolding lemmas).
    Term* to_term(ReId r, Theory& th);

    // ---- Node Inspection & Nullability ----
    const ReNode& node(ReId r) const noexcept { return nodes_[r]; }
    size_t num_nodes() const noexcept { return nodes_.size(); }

    // O(1) exact nullability (precomputed on hash-consed node creation).
    bool is_nullable(ReId r) const noexcept { return r < nodes_.size() && nodes_[r].nullable; }

    // Sound O(AST) lower bound on minimum string length in L(r).
    // Returns UINT32_MAX iff L(r) is provably empty; otherwise a sound lower bound <= 10^9.
    uint32_t syntactic_min_len(ReId r) const;

    // If L(r) is syntactically a single concrete string {w} (chain of singleton CharClasses / Eps),
    // returns w; otherwise std::nullopt.
    std::optional<UString> as_singleton_string(ReId r) const;

    // If L(r) is syntactically a finite set of at most `max_count` concrete strings
    // (built from Eps, small CharClass, Concat, Union, small Loop), returns all unique
    // strings in L(r); otherwise std::nullopt.
    std::optional<std::vector<UString>> as_finite_strings(ReId r, size_t max_count = 8) const;

    // ---- Symbolic & Concrete Derivatives ----
    // Returns a complete, pairwise-disjoint, target-merged minterm partition over [0, 0x2FFFF].
    // Each reachable target ReId (including kReNone when applicable) appears at most once.
    ReTransitionList transitions(ReId r);

    // Zero-copy shared handle to the memoized transition list (safe across cache evictions).
    ReTransitionListPtr transitions_shared(ReId r);

    // Single-character concrete derivative delta_cp(r).
    ReId derive_char(ReId r, uint32_t cp);

    // Multi-character concrete word derivative delta_w(r).
    ReId derive_word(ReId r, const UString& w);

    // ---- Ground Membership Evaluation ----
    // Exact membership test: returns true iff s in L(r).
    bool matches(const UString& s, ReId r);

    // Compiles re_term and tests membership; returns std::nullopt if re_term is not ground.
    std::optional<bool> matches(const UString& s, Term* re_term);

    // ---- Language Decision Procedures ----
    // Returns true iff L(r) is empty, false iff non-empty, std::nullopt if budget exceeded.
    std::optional<bool> is_empty(ReId r, uint32_t state_budget = 4096);

    // Returns true iff L(r1) <= L(r2), false iff a counterexample exists, std::nullopt if budget exceeded.
    std::optional<bool> check_inclusion(ReId r1, ReId r2, uint32_t state_budget = 4096);

    // Returns true iff L(r1) == L(r2) via Hopcroft-Karp union-find bisimulation.
    std::optional<bool> check_equiv(ReId r1, ReId r2, uint32_t state_budget = 4096);

    // Convenience overload compiling two ground RegLan Term*s and deciding L(r1) == L(r2).
    std::optional<bool> check_equiv(Term* r1, Term* r2, uint32_t state_budget = 8192);

    // Counts distinct strings in L(r) of exact length `len`, saturating at `cap`.
    // Returns std::nullopt if state_budget is exceeded.
    std::optional<uint64_t> count_strings_of_len(ReId r, size_t len, uint64_t cap,
                                                 uint32_t state_budget = 4096);

    // Enumerates up to `max_count` distinct strings in L(r) of exact length `len`.
    // Returns std::nullopt if budget exceeded or more than `max_count` strings exist.
    std::optional<std::vector<UString>> enumerate_strings_of_len(
        ReId r, size_t len, size_t max_count, uint32_t state_budget = 4096);

    // ---- Exact Witness Synthesis ----
    // Synthesizes a string w in L(r) avoiding `forbidden`.
    // - If `exact_len` is set: finds w with |w| == *exact_len (or proves NoWitness).
    // - If `exact_len` is std::nullopt: finds a shortest w in L(r) \ forbidden.
    WitnessResult find_witness(
        ReId r,
        std::optional<size_t> exact_len = std::nullopt,
        const std::unordered_set<UString>& forbidden = {},
        uint32_t state_budget = 8192);

    // Overload accepting std::unordered_set<UString, UStringHash> (matches StringModelBuilder).
    WitnessResult find_witness(
        ReId r,
        std::optional<size_t> exact_len,
        const std::unordered_set<UString, UStringHash>& forbidden,
        uint32_t state_budget = 8192);

    // Convenience overload compiling a ground Term* first.
    WitnessResult find_witness(
        Term* re_term,
        std::optional<size_t> exact_len = std::nullopt,
        const std::unordered_set<UString>& forbidden = {},
        uint32_t state_budget = 8192);

    // Pick a human-friendly representative character from a non-empty CharSet
    // (prefers lowercase ASCII, uppercase ASCII, digits, printable ASCII, then min_char).
    static uint32_t pick_nice_char(const CharSet& cs);

    // Cache maintenance
    void clear_caches();

private:
    struct NodeKey {
        ReKind kind = ReKind::None;
        ReId a = kInvalidRe;
        ReId b = kInvalidRe;
        uint32_t lo = 0;
        uint32_t hi = 0;
        CharSet chars;
        std::vector<ReId> kids;
        uint64_t hash = 0;

        bool operator==(const NodeKey& o) const noexcept {
            return kind == o.kind && a == o.a && b == o.b &&
                   lo == o.lo && hi == o.hi &&
                   chars == o.chars && kids == o.kids;
        }
    };

    struct NodeKeyHash {
        size_t operator()(const NodeKey& k) const noexcept {
            return static_cast<size_t>(k.hash);
        }
    };

    ReId intern(ReNode node);
    ReId mk_concat_atom(ReId a, ReId b);
    bool is_comp_of(ReId a, ReId b) const noexcept;

    ReTransitionListPtr compute_transitions(ReId r);
    ReTransitionListPtr map_concat_tail(const ReTransitionList& src, ReId tail);
    ReTransitionListPtr combine_transitions(const ReTransitionList& t1,
                                            const ReTransitionList& t2,
                                            bool is_union);

    // Structural helpers for fast emptiness & witness synthesis on Concat/Union/Loop/Inter.
    bool starts_with_all(ReId r) const noexcept;
    bool ends_with_all(ReId r) const noexcept;
    void flatten_concat_spine(ReId r, std::vector<ReId>& out) const;
    bool try_structural_match(const UString& s, size_t pos, size_t len,
                              ReId r, uint32_t depth, uint32_t& budget);
    std::optional<bool> is_empty_impl(ReId r, uint32_t state_budget, uint32_t depth);
    WitnessResult find_witness_bfs_empty_forb(ReId r, uint32_t state_budget);
    WitnessResult find_structural_witness(ReId r, size_t max_len,
                                          uint32_t state_budget, uint32_t depth);

    // Exact-length witness synthesis helper (fast paths + layered DAG backtracking).
    WitnessResult find_witness_exact_len(
        ReId r, size_t len,
        const std::unordered_set<UString>& forbidden,
        uint32_t state_budget);

    // Helper for Star(CharClass(cs)) / kReAll fast exact-length witness avoiding forbidden.
    static WitnessResult find_uniform_witness(
        const CharSet& cs, size_t len,
        const std::unordered_set<UString>& forbidden);

    // Helper: try candidate chars from `cs` in nice order (at most `limit` distinct chars).
    static void collect_candidate_chars(const CharSet& cs, size_t limit,
                                        std::vector<uint32_t>& out);

    // Helper: backward-prune layers[0..len] and run DFS to find a string not in `forbidden`.
    WitnessResult search_layers_for_witness(
        const std::vector<std::vector<ReId>>& layers,
        const std::unordered_set<UString>& forbidden);

    std::vector<ReNode> nodes_;
    std::unordered_map<NodeKey, ReId, NodeKeyHash> intern_table_;

    // Memoization caches (bounded)
    std::unordered_map<ReId, ReTransitionListPtr> trans_cache_;
    std::unordered_map<ReId, bool> empty_cache_;
    std::unordered_map<Term*, ReId, TermPtrHash, TermPtrEq> term_to_re_;

    // Recursion depth counter for safe cache eviction & guard
    uint32_t trans_depth_ = 0;

    // Optional node-allocation cap for bounded transitions_shared() inside is_empty_impl()
    size_t trans_node_limit_ = 0;
    bool trans_budget_exceeded_ = false;
};

} // namespace helix::strings
