#pragma once

#include "logic/bigint.hpp"
#include "logic/function_symbol.hpp"
#include "logic/rational.hpp"
#include "logic/sort.hpp"
#include "logic/term.hpp"
#include "logic/theory.hpp"
#include "theory/strings/string_rewriter.hpp"
#include "theory/strings/unicode_string.hpp"

#include <cstddef>
#include <cstdint>
#include <functional>
#include <span>
#include <string>
#include <string_view>
#include <unordered_map>
#include <utility>
#include <variant>
#include <vector>

namespace helix::sygus {

// Bit-vector value with width <= 64 (zero heap allocation, always masked to `width` bits).
struct FastBV {
    uint64_t val = 0;
    uint32_t width = 0;

    bool operator==(const FastBV& o) const noexcept {
        return width == o.width && val == o.val;
    }
};

// Bit-vector value with width > 64 (always normalized to [0, 2^width - 1]).
struct BigBV {
    BigInt val;
    uint32_t width = 0;

    bool operator==(const BigBV& o) const noexcept {
        return width == o.width && val == o.val;
    }
};

// Arena-free tagged concrete value for high-throughput SyGuS evaluation and
// observational-equivalence hashing.
//
// Canonical representation invariants:
//   - Any integer in [INT64_MIN, INT64_MAX] is stored as Kind::Int64 (never BigIntVal).
//   - Any bit-vector with width <= 64 is stored as Kind::FastBv (never BigBv), masked to `width` bits.
//   - Any bit-vector with width > 64 is stored as Kind::BigBv, normalized mod 2^width.
//   - Kind::Real always stores a finite Rational.
//   - Kind::TermFallback is used only for FP, FF, Array, Datatype, RegLan, RM, and model values.
class ConcreteValue {
public:
    enum class Kind : uint8_t {
        Invalid = 0,
        Bool,
        Int64,
        BigIntVal,
        Real,
        FastBv,
        BigBv,
        String,
        TermFallback,
    };

    ConcreteValue() noexcept : data_(std::monostate{}) {}

    static ConcreteValue invalid() noexcept { return ConcreteValue{}; }
    static ConcreteValue from_bool(bool b) noexcept { return ConcreteValue(b); }
    static ConcreteValue from_int(int64_t v) noexcept { return ConcreteValue(v); }
    static ConcreteValue from_bigint(const BigInt& v);
    static ConcreteValue from_real(const Rational& r);
    static ConcreteValue from_real(int64_t num, int64_t den = 1);
    static ConcreteValue from_bv(uint64_t v, uint32_t width);
    static ConcreteValue from_bv(const BigInt& v, uint32_t width);
    static ConcreteValue from_string(strings::UString u);
    static ConcreteValue from_utf8(std::string_view utf8);
    static ConcreteValue from_ascii(std::string_view ascii);
    static ConcreteValue from_term_fallback(Term* t) noexcept;

    Kind kind() const noexcept { return static_cast<Kind>(data_.index()); }
    bool is_valid() const noexcept { return kind() != Kind::Invalid; }
    bool is_bool() const noexcept { return kind() == Kind::Bool; }
    bool is_int64() const noexcept { return kind() == Kind::Int64; }
    bool is_bigint() const noexcept { return kind() == Kind::BigIntVal; }
    bool is_int() const noexcept { return kind() == Kind::Int64 || kind() == Kind::BigIntVal; }
    bool is_real() const noexcept { return kind() == Kind::Real; }
    bool is_fast_bv() const noexcept { return kind() == Kind::FastBv; }
    bool is_big_bv() const noexcept { return kind() == Kind::BigBv; }
    bool is_bv() const noexcept { return kind() == Kind::FastBv || kind() == Kind::BigBv; }
    bool is_string() const noexcept { return kind() == Kind::String; }
    bool is_term_fallback() const noexcept { return kind() == Kind::TermFallback; }

    bool as_bool() const noexcept { return std::get<bool>(data_); }
    int64_t as_i64() const noexcept { return std::get<int64_t>(data_); }
    BigInt as_bigint() const;
    const Rational& as_real() const noexcept { return std::get<Rational>(data_); }
    Rational to_rational() const;
    uint32_t bv_width() const noexcept;
    uint64_t bv_u64() const noexcept { return std::get<FastBV>(data_).val; }
    BigInt bv_bigint() const;
    const strings::UString& as_string() const noexcept { return std::get<strings::UString>(data_); }
    Term* as_term_fallback() const noexcept { return std::get<Term*>(data_); }

    bool operator==(const ConcreteValue& o) const noexcept;
    bool operator!=(const ConcreteValue& o) const noexcept { return !(*this == o); }

    size_t hash() const noexcept;
    std::string to_string() const;

private:
    using Storage = std::variant<
        std::monostate,
        bool,
        int64_t,
        BigInt,
        Rational,
        FastBV,
        BigBV,
        strings::UString,
        Term*>;

    explicit ConcreteValue(bool b) noexcept : data_(b) {}
    explicit ConcreteValue(int64_t v) noexcept : data_(v) {}
    explicit ConcreteValue(BigInt v) : data_(std::move(v)) {}
    explicit ConcreteValue(Rational r) : data_(std::move(r)) {}
    explicit ConcreteValue(FastBV bv) noexcept : data_(bv) {}
    explicit ConcreteValue(BigBV bv) : data_(std::move(bv)) {}
    explicit ConcreteValue(strings::UString s) : data_(std::move(s)) {}
    explicit ConcreteValue(Term* t) noexcept : data_(t) {}

    Storage data_;
};

struct ConcreteValueHash {
    size_t operator()(const ConcreteValue& v) const noexcept { return v.hash(); }
};

// Positional assignment of formal parameters for one evaluation example point.
using SamplePoint = std::vector<ConcreteValue>;

// Vector of output ConcreteValues across all points in a SampleTable.
using EvalSignature = std::vector<ConcreteValue>;

struct EvalSignatureHash {
    size_t operator()(const EvalSignature& sig) const noexcept;
};

// Table of concrete example points indexed by formal parameter position.
class SampleTable {
public:
    SampleTable() = default;
    explicit SampleTable(std::vector<TermVariable*> params) : params_(std::move(params)) {}

    void set_params(std::span<TermVariable* const> params) {
        params_.assign(params.begin(), params.end());
    }
    const std::vector<TermVariable*>& params() const noexcept { return params_; }
    size_t num_params() const noexcept { return params_.size(); }

    size_t add_point(SamplePoint pt) {
        size_t idx = points_.size();
        points_.push_back(std::move(pt));
        return idx;
    }

    size_t size() const noexcept { return points_.size(); }
    bool empty() const noexcept { return points_.empty(); }
    void clear() noexcept { points_.clear(); }

    const SamplePoint& point(size_t idx) const noexcept { return points_[idx]; }
    const std::vector<SamplePoint>& points() const noexcept { return points_; }

private:
    std::vector<TermVariable*> params_;
    std::vector<SamplePoint> points_;
};

// Arena-free evaluator for ground and open SMT-LIB terms over SamplePoints.
// Hot-path theories (Bool, Int, Real, BV, String, ITE, =, distinct) allocate
// ZERO Term* nodes in Theory's arena. FP, FF, Array, Datatype, and RegLan
// delegate cleanly to Helix's ModelBuilder evaluators and reusable StringRewriter.
class SygusEvaluator {
public:
    using FunEvalFn = std::function<ConcreteValue(FunctionSymbol*, std::span<const ConcreteValue>)>;

    explicit SygusEvaluator(Theory& th, bool default_on_unspecified_fp = false);

    Theory& theory() noexcept { return th_; }
    const Theory& theory() const noexcept { return th_; }

    void set_default_on_unspecified_fp(bool v) noexcept { default_on_unspecified_fp_ = v; }
    bool default_on_unspecified_fp() const noexcept { return default_on_unspecified_fp_; }

    void set_fun_evaluator(FunEvalFn fn) { fun_eval_ = std::move(fn); }
    void bind_const(FunctionSymbol* fn, ConcreteValue val) {
        if (fn) const_bindings_[fn] = std::move(val);
    }
    void clear_const_bindings() { const_bindings_.clear(); }

    // Evaluate a closed ground term.
    ConcreteValue eval_ground(Term* t);

    // Evaluate a term at a single SamplePoint with positional formal parameters.
    ConcreteValue eval_point(Term* t, const SamplePoint& pt,
                             std::span<TermVariable* const> formal_params);

    // Evaluate a term at point `point_idx` of `samples` (using `samples.params()`).
    ConcreteValue eval_point(Term* t, const SampleTable& samples, size_t point_idx);

    // Evaluate a term under an explicit variable map.
    ConcreteValue eval_with_env(Term* t,
                                const std::unordered_map<const TermVariable*, ConcreteValue>& env);

    // Evaluate a term across every point in `samples`, writing results to `out_sig`.
    // Returns true iff every point produced a valid ConcreteValue.
    bool eval_all(Term* t, const SampleTable& samples, EvalSignature& out_sig);
    bool eval_all(Term* t, const SampleTable& samples,
                  std::span<TermVariable* const> formal_params,
                  EvalSignature& out_sig);

    // Convert between SMT-LIB model value Term* and ConcreteValue.
    ConcreteValue from_term(const Term* t) const;
    Term* to_term(const ConcreteValue& v, Sort* expected_sort = nullptr) const;

    static ConcreteValue from_term_static(const Term* t);
    static Term* to_term(Theory& th, const ConcreteValue& v, Sort* expected_sort = nullptr);

private:
    struct EvalFrame {
        const SamplePoint* point = nullptr;
        std::span<TermVariable* const> formal_params;
        const std::unordered_map<const TermVariable*, ConcreteValue>* var_env = nullptr;
        std::vector<std::pair<const TermVariable*, ConcreteValue>> local_stack;
    };

    ConcreteValue eval_rec(Term* t, EvalFrame& frame, uint32_t depth);
    ConcreteValue eval_app(ApplicationTerm* app, EvalFrame& frame, uint32_t depth);
    ConcreteValue eval_arith_app(ApplicationTerm* app, EvalFrame& frame, uint32_t depth);
    ConcreteValue eval_bv_app(ApplicationTerm* app, EvalFrame& frame, uint32_t depth);
    ConcreteValue eval_string_app(ApplicationTerm* app, EvalFrame& frame, uint32_t depth);
    ConcreteValue eval_array_select(Term* arr_term, const ConcreteValue& idx,
                                    EvalFrame& frame, uint32_t depth);
    ConcreteValue eval_fallback_delegate(ApplicationTerm* app, EvalFrame& frame, uint32_t depth);

    bool values_equal(const ConcreteValue& a, const ConcreteValue& b) const;
    Term* canonical_store_term(Term* base, Term* idx, Term* val) const;

    Theory& th_;
    strings::StringRewriter str_rewriter_;
    bool default_on_unspecified_fp_ = false;
    FunEvalFn fun_eval_;
    std::unordered_map<FunctionSymbol*, ConcreteValue> const_bindings_;
};

// Per-nonterminal (uint32_t NtId) path-compressed hash-trie indexing output
// EvalSignature vectors over a SampleTable for O(1) observational-equivalence
// deduplication.
//
// Partial / undefined (Invalid) values are never merged with other terms:
// if a candidate evaluates to Invalid on any checked example point, it is kept
// without poisoning the trie.
class ExampleEvalCache {
public:
    struct InsertResult {
        bool inserted = false;       // true if candidate is newly accepted (not pruned)
        Term* representative = nullptr; // surviving representative (candidate if inserted, else existing)
    };

    ExampleEvalCache() = default;

    // Eager API: insert/lookup using a precomputed EvalSignature of length `samples.size()`.
    InsertResult insert(uint32_t nt_id, const EvalSignature& sig, Term* candidate);
    Term* lookup(uint32_t nt_id, const EvalSignature& sig) const;

    // Lazy API: evaluates `candidate` on only as many sample points as needed to
    // distinguish it from existing representatives in `nt_id`'s trie.
    InsertResult insert_lazy(uint32_t nt_id, Term* candidate,
                             SygusEvaluator& evaluator,
                             const SampleTable& samples);
    InsertResult insert_lazy(uint32_t nt_id, Term* candidate,
                             SygusEvaluator& evaluator,
                             const SampleTable& samples,
                             std::span<TermVariable* const> formal_params);

    // Clear all cached tries (e.g. when resetting CEGIS enumeration after new examples).
    void clear() { tries_.clear(); }
    void clear_nt(uint32_t nt_id) { tries_.erase(nt_id); }

    // Incrementally extend stored eager leaf signatures after one or more new points
    // have been appended to `samples`. (Lazy leaves automatically extend on demand.)
    void on_point_appended(SygusEvaluator& evaluator, const SampleTable& samples);
    void on_point_appended(SygusEvaluator& evaluator, const SampleTable& samples,
                           std::span<TermVariable* const> formal_params);

    size_t size(uint32_t nt_id) const noexcept;
    size_t total_size() const noexcept;
    bool empty() const noexcept { return total_size() == 0; }

private:
    struct TrieNode {
        Term* term = nullptr;
        EvalSignature cached_sig; // Evaluated values for `term` (full for eager, prefix for lazy)
        std::unordered_map<ConcreteValue, uint32_t, ConcreteValueHash> children;
    };

    struct NtTrie {
        std::vector<TrieNode> nodes; // node 0 is root
        size_t num_entries = 0;

        NtTrie() { nodes.emplace_back(); }
        uint32_t alloc_leaf(Term* t, EvalSignature sig) {
            uint32_t id = static_cast<uint32_t>(nodes.size());
            nodes.emplace_back();
            nodes[id].term = t;
            nodes[id].cached_sig = std::move(sig);
            return id;
        }
    };

    NtTrie& get_or_create_trie(uint32_t nt_id);

    std::unordered_map<uint32_t, NtTrie> tries_;
};

} // namespace helix::sygus
