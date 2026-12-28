#pragma once

#include "logic/script.hpp"
#include "logic/term.hpp"
#include "logic/theory.hpp"
#include "sygus/sygus_enumerator.hpp"
#include "sygus/sygus_eval.hpp"
#include "sygus/sygus_grammar.hpp"
#include "sygus/sygus_rewriter.hpp"
#include "sygus/sygus_verifier.hpp"
#include "util/timeout.hpp"

#include <cstddef>
#include <cstdint>
#include <functional>
#include <memory>
#include <optional>
#include <span>
#include <string>
#include <unordered_set>
#include <utility>
#include <vector>

namespace helix::sygus {

// Compact dynamic bitset over example indices [0, num_bits).
class ExampleBitSet {
public:
    ExampleBitSet() = default;
    explicit ExampleBitSet(size_t num_bits, bool init_all_ones = false);

    size_t num_bits() const noexcept { return nbits_; }
    bool empty_universe() const noexcept { return nbits_ == 0; }

    void set(size_t idx) noexcept;
    void reset(size_t idx) noexcept;
    bool test(size_t idx) const noexcept;
    void set_all() noexcept;
    void clear_all() noexcept;

    size_t count() const noexcept;
    bool any() const noexcept;
    bool none() const noexcept { return !any(); }
    bool all() const noexcept;

    bool is_subset_of(const ExampleBitSet& other) const noexcept;
    bool is_superset_of(const ExampleBitSet& other) const noexcept {
        return other.is_subset_of(*this);
    }
    bool intersects(const ExampleBitSet& other) const noexcept;

    ExampleBitSet bitwise_and(const ExampleBitSet& other) const;
    ExampleBitSet bitwise_or(const ExampleBitSet& other) const;
    ExampleBitSet bitwise_not() const;
    void or_in_place(const ExampleBitSet& other) noexcept;

    // Iteration over set bit indices. Returns nbits() when no further bit is set.
    size_t first_set() const noexcept;
    size_t next_set(size_t after) const noexcept;

    bool operator==(const ExampleBitSet& other) const noexcept {
        return nbits_ == other.nbits_ && words_ == other.words_;
    }
    bool operator!=(const ExampleBitSet& other) const noexcept { return !(*this == other); }

    size_t hash() const noexcept;

private:
    void mask_tail() noexcept;

    size_t nbits_ = 0;
    std::vector<uint64_t> words_;
};

struct ExampleBitSetHash {
    size_t operator()(const ExampleBitSet& b) const noexcept { return b.hash(); }
};

// Bitvector-indexed binary trie with subtree-union pruning over satisfied example subsets.
// Prunes dominated return terms whose satisfied-example mask is a subset of an already-seen
// smaller/earlier term.
class SubsumeTrie {
public:
    struct Entry {
        Term* term = nullptr;
        ExampleBitSet mask;
        uint32_t term_size = 0;
    };

    explicit SubsumeTrie(size_t num_bits = 0);

    void reset(size_t num_bits);

    // Returns true iff an already-stored entry has a mask M with `mask` subset of M.
    bool is_subsumed(const ExampleBitSet& mask) const noexcept;

    // Inserts (term, mask) iff not subsumed by any existing entry.
    // Returns true if inserted, false if dominated/subsumed.
    bool insert_if_not_subsumed(const ExampleBitSet& mask, Term* term, uint32_t term_size);

    // Returns the first (smallest) stored term that satisfies every bit in `subset`, or nullptr.
    Term* find_covering_term(const ExampleBitSet& subset) const noexcept;

    size_t num_bits() const noexcept { return nbits_; }
    size_t size() const noexcept { return entries_.size(); }
    bool empty() const noexcept { return entries_.empty(); }
    const std::vector<Entry>& entries() const noexcept { return entries_; }

private:
    struct Node {
        int32_t child[2] = {-1, -1};
        bool terminal = false;
        ExampleBitSet union_mask;
    };

    bool is_subsumed_rec(int32_t node_idx, size_t bit_idx, const ExampleBitSet& mask) const noexcept;

    size_t nbits_ = 0;
    std::vector<Node> nodes_;
    std::vector<Entry> entries_;
};

// Divide-and-conquer strategy types derived from a SyGuS grammar.
enum class StrategyKind : uint8_t {
    STRAT_ID = 0,            // Base leaf enumerator
    STRAT_ITE,               // Conditional branching (ite cond_nt left_nt right_nt)
    STRAT_CONCAT_PREFIX,     // String prefix concatenation (str.++ head_nt tail_nt)
    STRAT_CONCAT_SUFFIX,     // String suffix concatenation (str.++ head_nt tail_nt)
    STRAT_BV_BITWISE,        // Bit-vector bitwise combination (bvor / bvand / bvxor)
};

struct StrategyNode {
    StrategyKind kind = StrategyKind::STRAT_ID;
    NtId root_nt = kInvalidNt;
    NtId cond_nt = kInvalidNt;
    NtId left_nt = kInvalidNt;
    NtId right_nt = kInvalidNt;
    size_t rule_idx = 0;
    bool left_recursive = false;
    bool right_recursive = false;

    // Template-based ITE metadata (e.g., `(define-fun im (x y z) (ite (= x #x1) y z))`
    // normalized into a TEMPLATE_TERM rule `(ite cond_body(slot_c) slot_t slot_f)`).
    bool is_template_ite = false;
    uint8_t ite_cond_pos = 0;
    uint8_t ite_then_pos = 1;
    uint8_t ite_else_pos = 2;
    Term* ite_cond_body = nullptr;
    TermVariable* ite_cond_slot = nullptr;
    bool has_cond_eq_const = false;
    ConcreteValue ite_cond_eq_const;
};

// Analyzed grammar strategy tree for PBE / CEGIS unification.
struct SygusUnifStrategy {
    NtId start_nt = kInvalidNt;
    NtId leaf_nt = kInvalidNt;

    bool has_ite = false;
    StrategyNode ite_node;

    bool has_concat_prefix = false;
    bool has_concat_suffix = false;
    StrategyNode concat_prefix_node;
    StrategyNode concat_suffix_node;

    bool has_bv_or = false;
    bool has_bv_and = false;
    bool has_bv_xor = false;
    bool has_bv_add = false;
    bool has_bv_not = false;

    // Top-level operators/rules automatically excluded from the leaf enumerator.
    std::unordered_set<std::string> leaf_excluded_top_ops;
    std::vector<size_t> leaf_excluded_top_rules;
    std::vector<StrategyNode> nodes;

    bool has_concat() const noexcept { return has_concat_prefix || has_concat_suffix; }
    bool has_bv_bitwise() const noexcept {
        return has_bv_or || has_bv_and || has_bv_xor || has_bv_add;
    }
    bool has_divide_and_conquer() const noexcept {
        return has_ite || has_concat() || has_bv_bitwise();
    }

    static SygusUnifStrategy analyze(const SygusGrammar& grammar);
    static SygusGrammar make_subgrammar(const SygusGrammar& grammar, NtId root_nt);
};

// Concrete input/output example for Programming-By-Example (PBE) synthesis.
struct IoExample {
    SamplePoint inputs;
    ConcreteValue output;
};

struct UnifOptions {
    RewriteLevel rewrite_level = RewriteLevel::EXTENDED;
    bool minimize_grammar = true;
    bool check_synth_sol = false;
    bool strip_inner_concat = false;  // Strip recursive str.++ from leaf/cond sub-grammars
    uint32_t max_leaf_size = 0;       // 0 = adaptive default
    uint32_t max_cond_size = 0;       // 0 = adaptive default
    uint64_t max_leaves = 65536;
    uint64_t max_conds = 8192;
    uint32_t max_ite_depth = 12;
    uint32_t max_concat_depth = 12;
    uint32_t max_rounds = 1024;
    int64_t time_budget_ms = 5000;
    int64_t verify_timeout_ms = 0;
    std::string sat_solver = "auto";
};

struct UnifStats {
    uint64_t leaves_enumerated = 0;
    uint64_t leaves_kept = 0;
    uint64_t leaves_subsumed = 0;
    uint64_t leaves_pruned_substr = 0;
    uint64_t conds_enumerated = 0;
    uint64_t conds_kept = 0;
    uint64_t tree_attempts = 0;
    uint64_t concat_attempts = 0;
    uint64_t bv_attempts = 0;
    uint64_t verify_calls = 0;
    uint64_t cex_count = 0;
};

// Information-gain ITE decision tree synthesizer shared by SygusUnifIo and CegisUnif.
class PointSeparator {
public:
    struct CondEntry {
        Term* cond = nullptr;
        ExampleBitSet true_mask;
        uint32_t term_size = 0;
    };

    using LeafFallbackFn = std::function<Term*(const ExampleBitSet&)>;
    using IteBuilderFn = std::function<Term*(Term*, Term*, Term*)>;

    PointSeparator(Theory& th,
                   const SubsumeTrie& leaves,
                   std::span<const CondEntry> conds,
                   bool left_recursive_ite = true,
                   bool right_recursive_ite = true,
                   uint32_t max_depth = 8,
                   LeafFallbackFn leaf_fallback = nullptr,
                   IteBuilderFn ite_builder = nullptr);

    // Builds an ITE decision tree over `leaves` and `conds` covering every point in `active`,
    // choosing splitting predicates by maximum Shannon information gain.
    // Returns nullptr if `active` cannot yet be separated/covered.
    Term* build(const ExampleBitSet& active) const;

    // Computes Shannon entropy H(subset) over the covering leaf distribution.
    double subset_entropy(const ExampleBitSet& subset) const;

private:
    Term* build_rec(const ExampleBitSet& subset, uint32_t depth) const;
    bool can_cover_point(size_t pt_idx) const;

    Theory& th_;
    const SubsumeTrie& leaves_;
    std::span<const CondEntry> conds_;
    bool left_recursive_ite_ = true;
    bool right_recursive_ite_ = true;
    uint32_t max_depth_ = 8;
    LeafFallbackFn leaf_fallback_;
    IteBuilderFn ite_builder_;
    mutable std::vector<int8_t> fallback_singleton_cache_; // -1 unknown, 0 no, 1 yes
};

// Divide-and-conquer PBE synthesis engine for a single synth-fun given concrete I/O examples.
// Supports:
//   - Shannon information-gain ITE decision trees with SubsumeTrie dominance pruning,
//   - String prefix/suffix `str.++` divide-and-conquer with negative-substring invariance pruning,
//   - Bit-vector bitwise (`bvor`/`bvand`/`bvxor`) + ITE divide-and-conquer.
class SygusUnifIo {
public:
    SygusUnifIo(Theory& th,
                const SynthFunDecl& sf,
                std::vector<IoExample> examples,
                UnifOptions opts = {},
                const TimeoutHandler* timeout = nullptr);

    // Attempts to synthesize a grammar-compliant body matching all I/O examples.
    // Returns nullptr if budget is exhausted (never falsely declares infeasibility).
    Term* synthesize();

    const SygusUnifStrategy& strategy() const noexcept { return strategy_; }
    const UnifStats& stats() const noexcept { return stats_; }

private:
    struct StrLeaf {
        Term* term = nullptr;
        uint32_t size = 0;
        std::vector<strings::UString> vals;
    };

    struct BvLeaf {
        Term* term = nullptr;
        uint32_t size = 0;
        uint32_t width = 0;
        std::vector<BigInt> vals;
    };

    bool is_timed_out() const;
    void pump_leaves(uint32_t batch_budget);
    void pump_conds(uint32_t batch_budget);
    void record_cond_candidate(Term* cond_raw, uint32_t csize, const EvalSignature* pre_sig);
    Term* make_ite_term(Term* cond_raw, Term* br_t, Term* br_f);

    Term* try_synthesize_from_pools(bool allow_expensive_fallback);
    Term* solve_string_concat(const ExampleBitSet& subset,
                              const std::vector<strings::UString>& rem_targets,
                              uint32_t depth,
                              uint32_t& node_budget);
    Term* solve_string_concat_for_subset(const ExampleBitSet& subset);
    Term* solve_bv_bitwise_for_subset(const ExampleBitSet& subset);
    Term* solve_ite_for_string_targets(const ExampleBitSet& subset,
                                       const std::vector<strings::UString>& rem_targets,
                                       uint32_t ite_depth,
                                       uint32_t concat_depth,
                                       uint32_t& node_budget);

    Theory& th_;
    SynthFunDecl sf_;
    std::vector<IoExample> examples_;
    UnifOptions opts_;
    const TimeoutHandler* timeout_ = nullptr;
    int64_t deadline_ms_ = 0;

    SygusUnifStrategy strategy_;
    SygusRewriter rewriter_;
    SygusEvaluator evaluator_;
    SampleTable sample_table_;

    std::unique_ptr<SygusEnumerator> leaf_enum_;
    std::unique_ptr<SygusEnumerator> cond_enum_;
    std::unordered_map<NtId, std::unordered_set<Term*, TermPtrHash, TermPtrEq>> leaf_rw_seen_;
    std::unordered_map<NtId, std::unordered_set<Term*, TermPtrHash, TermPtrEq>> cond_rw_seen_;
    ExampleEvalCache leaf_eval_cache_;
    ExampleEvalCache cond_eval_cache_;

    SubsumeTrie leaf_subsume_;
    ExampleBitSet covered_pts_mask_;
    std::vector<PointSeparator::CondEntry> cond_entries_;
    std::unordered_set<ExampleBitSet, ExampleBitSetHash> seen_cond_masks_;
    bool share_leaf_as_cond_ = false;
    bool pool_dirty_ = false;

    // String divide-and-conquer pools (with negative-substring invariance pruning).
    std::vector<strings::UString> target_strings_;
    std::vector<StrLeaf> str_leaves_;
    std::unordered_set<EvalSignature, EvalSignatureHash> seen_str_sigs_;
    std::unordered_set<size_t> concat_failed_memo_;
    std::unordered_map<ExampleBitSet, Term*, ExampleBitSetHash> concat_subset_cache_;

    // Bit-vector divide-and-conquer pools.
    std::vector<BigInt> target_bvs_;
    uint32_t bv_width_ = 0;
    std::vector<BvLeaf> bv_leaves_;
    std::unordered_set<EvalSignature, EvalSignatureHash> seen_bv_sigs_;
    std::unordered_map<ExampleBitSet, Term*, ExampleBitSetHash> bv_subset_cache_;

    UnifStats stats_;
};

// Generalization of divide-and-conquer unification to non-PBE CEGIS refinement lemmas
// (e.g., CLIA piecewise functions such as max4, max5, array_search_3, clamping, and
// multi-call / nested refinement lemmas via concrete point purification).
class CegisUnif {
public:
    CegisUnif(Theory& th,
              const SynthConjecture& conj,
              UnifOptions opts = {},
              const TimeoutHandler* timeout = nullptr);

    // Attempts to synthesize a verified solution for a single-function conjecture using
    // strategy-guided leaf/condition enumeration and Shannon-entropy PointSeparator trees.
    // Returns std::nullopt if the conjecture is not amenable or the unification budget is
    // exhausted (caller should fall back to CegisEngine).
    std::optional<SynthResult> solve(
        SynthVerifier& verifier,
        const std::vector<std::vector<Term*>>& blocked_solutions = {});

    const UnifStats& stats() const noexcept { return stats_; }

private:
    struct LeafItem {
        Term* term = nullptr;
        uint32_t size = 0;
    };

    struct CondItem {
        Term* cond = nullptr;
        uint32_t size = 0;
    };

    bool is_timed_out() const;
    bool eval_leaf_on_single_call_cex(Term* leaf, size_t cex_idx);
    bool eval_cond_on_point(Term* cond, const SamplePoint& pt, bool& out_val);
    bool eval_conjecture_with_body(Term* body, const SamplePoint& cex_pt);
    bool eval_conjecture_with_point_map(
        const SamplePoint& cex_pt,
        const std::unordered_map<SamplePoint, ConcreteValue, EvalSignatureHash>& pt_vals,
        std::vector<SamplePoint>* out_queried_pts = nullptr);

    std::optional<SynthResult> solve_single_call_pure(
        SynthVerifier& verifier,
        const SygusUnifStrategy& strat,
        const std::vector<std::vector<Term*>>& blocked_solutions);

    std::optional<SynthResult> solve_purified_multi_call(
        SynthVerifier& verifier,
        const SygusUnifStrategy& strat,
        const std::vector<std::vector<Term*>>& blocked_solutions);

    std::optional<std::vector<ConcreteValue>> solve_head_selection(
        const std::vector<SamplePoint>& purified_pts,
        const std::vector<LeafItem>& leaves,
        const std::vector<std::vector<ConcreteValue>>& leaf_vals,
        const std::vector<SamplePoint>& cex_pts);

    std::optional<SynthResult> finalize_verified(
        Term* body,
        SynthVerifier& verifier,
        const std::vector<std::vector<Term*>>& blocked_solutions);

    Theory& th_;
    SynthConjecture conj_;
    UnifOptions opts_;
    const TimeoutHandler* timeout_ = nullptr;
    int64_t deadline_ms_ = 0;

    SygusRewriter rewriter_;
    SygusEvaluator evaluator_;
    std::vector<SamplePoint> cex_points_;
    std::vector<SamplePoint> call_inputs_;
    UnifStats stats_;
};

} // namespace helix::sygus
