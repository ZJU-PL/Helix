#pragma once

#include "logic/sort.hpp"
#include "logic/term.hpp"
#include "logic/theory.hpp"
#include "sygus/sygus_eval.hpp"

#include <cstddef>
#include <cstdint>
#include <random>
#include <span>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace helix::sygus {

struct SamplerOptions {
    uint64_t seed = 0x5EED123456789ABCULL;
    size_t num_points = 64;               // Initial sample point count when initialize() uses default
    double boundary_bias = 0.55;          // Per-coordinate probability of picking a boundary value
    bool deduplicate_points = true;       // Avoid duplicate SamplePoints in the SampleTable
    bool default_on_unspecified_fp = false; // Must stay false so partial FP ops evaluate to Invalid
    uint32_t max_dt_depth = 2;            // Maximum constructor nesting depth for sampled Datatypes
    uint32_t max_array_stores = 3;        // Maximum store updates on sampled Arrays
};

struct EvalCheckResult {
    ConcreteValue value;
    bool is_partial = false;
};

// Multi-theory boundary-biased random SampleTable generator and partiality-aware
// evaluator for syntax-guided rewrite discovery, unsoundness checking, and query
// synthesis.
//
// Supported sorts: Bool, Int, Real, BitVec (<= 64 and > 64), String, FloatingPoint,
// RoundingMode, FiniteField, Datatypes (monomorphic, parametric, recursive), Arrays,
// RegLan, and Uninterpreted sorts.
//
// Partiality guard: operations with unspecified SMT-LIB semantics at certain inputs
// (Int div/mod by 0, Real / by 0, fp.min/fp.max on (+0, -0), fp.to_sbv/fp.to_ubv on
// NaN/Inf/out-of-range, fp.to_real on NaN/Inf, wrong-constructor DT selectors)
// produce ConcreteValue::invalid() and are marked partial so downstream consumers
// never confuse unspecified semantics with semantic disagreement.
class SygusSampler {
public:
    explicit SygusSampler(Theory& th, SamplerOptions opts = {});

    // Initialize the sampler for `vars`, generating up to `num_points` (or opts_.num_points
    // if 0) deterministic boundary-seeded + boundary-biased random sample points.
    void initialize(std::span<TermVariable* const> vars, size_t num_points = 0);

    // Append up to `count` additional sample points (respecting deduplication and finite domains).
    // Returns the number of points actually added.
    size_t add_samples(size_t count);

    // Append an explicit counterexample / user sample point (returns its index, or existing index
    // if deduplication is active and an identical point is already present).
    size_t add_point(SamplePoint pt);

    // Sample a single concrete value of `sort` (boundary-biased).
    ConcreteValue sample_value(Sort* sort, uint32_t depth = 0);

    // Return the deterministic boundary pool for `sort`.
    const std::vector<ConcreteValue>& boundary_values(Sort* sort);

    // Evaluate `t` at `point_idx` (returns ConcreteValue::invalid() on partial/unsupported points).
    ConcreteValue evaluate(Term* t, size_t point_idx);

    // Evaluate `t` at `point_idx` and report whether the evaluation hit a partial/unspecified point.
    EvalCheckResult evaluate_checked(Term* t, size_t point_idx);

    // Returns true iff `t` evaluates to Invalid at `point_idx`.
    bool is_partial_at(Term* t, size_t point_idx);

    // Strict partiality check: returns true iff `t` or ANY subterm of `t` evaluates to Invalid
    // (partial/unspecified) at `point_idx`.
    bool has_partial_subterm_at(Term* t, size_t point_idx);

    const SampleTable& samples() const noexcept { return samples_; }
    size_t num_points() const noexcept { return samples_.size(); }
    const std::vector<TermVariable*>& vars() const noexcept { return samples_.params(); }
    SygusEvaluator& evaluator() noexcept { return evaluator_; }
    const SygusEvaluator& evaluator() const noexcept { return evaluator_; }
    Theory& theory() noexcept { return th_; }
    const SamplerOptions& options() const noexcept { return opts_; }

private:
    ConcreteValue sample_bool();
    ConcreteValue sample_int();
    ConcreteValue sample_real();
    ConcreteValue sample_bv(uint32_t width);
    ConcreteValue sample_string();
    ConcreteValue sample_fp(uint32_t eb, uint32_t sb);
    ConcreteValue sample_rm();
    ConcreteValue sample_ff(const BigInt& order);
    ConcreteValue sample_datatype(Sort* dt_sort, uint32_t depth);
    ConcreteValue sample_array(Sort* arr_sort, uint32_t depth);
    ConcreteValue sample_reglan();
    ConcreteValue sample_uninterpreted(Sort* s);

    std::vector<ConcreteValue> build_boundary_pool(Sort* sort);
    void seed_deterministic_boundary_points(size_t target_points);
    bool record_point_if_unique(SamplePoint pt);

    Theory& th_;
    SamplerOptions opts_;
    SygusEvaluator evaluator_;
    SampleTable samples_;
    std::mt19937_64 rng_;
    std::unordered_map<Sort*, std::vector<ConcreteValue>> boundary_cache_;
    std::unordered_set<EvalSignature, EvalSignatureHash> seen_points_;
};

// Lazy evaluation partition trie indexing terms by their ConcreteValue outputs
// on a SygusSampler's SampleTable.
//
// Evaluates additional sample points ONLY on collision with an existing representative.
// Partial / invalid evaluations never corrupt the trie: if a candidate hits an Invalid
// output on a needed point, it is reported with `had_partial = true` without merging it
// with another term.
class LazyTrie {
public:
    struct InsertResult {
        Term* representative = nullptr; // Matching existing representative on collision, else candidate
        bool is_new = false;            // True if candidate created a new equivalence class
        bool had_partial = false;       // True if candidate hit a partial/invalid evaluation
    };

    LazyTrie() = default;

    // Lazily insert `candidate` using `sampler`.
    // Returns:
    //   - `{candidate, true, false}` if `candidate` is distinguished from all stored terms
    //     (new equivalence class).
    //   - `{rep, false, false}` if `candidate` agrees with `rep` on ALL points in `sampler`
    //     (candidate equivalence pair `(candidate, rep)`!).
    //   - `{candidate, false, true}` if `candidate` hit a partial/invalid evaluation.
    InsertResult add(Term* candidate, SygusSampler& sampler);

    void clear();

    size_t num_classes() const noexcept { return num_classes_; }
    size_t num_nodes() const noexcept { return nodes_.size(); }
    uint64_t total_evals() const noexcept { return total_evals_; }

private:
    struct Node {
        Term* term = nullptr;
        std::vector<ConcreteValue> prefix_vals;
        std::unordered_map<ConcreteValue, uint32_t, ConcreteValueHash> children;
    };

    uint32_t alloc_node(Term* t, std::vector<ConcreteValue> vals);

    std::vector<Node> nodes_;
    size_t num_classes_ = 0;
    uint64_t total_evals_ = 0;
};

} // namespace helix::sygus
