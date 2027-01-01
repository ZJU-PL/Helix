#pragma once

#include "chc/engines/ice/chc_ice.hpp"

#include "logic/bigint.hpp"
#include "logic/rational.hpp"

#include <cstdint>
#include <functional>
#include <optional>
#include <random>
#include <span>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace helix::chc::ice_detail {

// =========================================================================
// Canonical Ground Samples
// =========================================================================

using SampleId = uint32_t;
inline constexpr SampleId INVALID_SAMPLE = UINT32_MAX;

struct SampleKey {
    uint32_t rel_id = 0;
    std::vector<Term*> vals;

    bool operator==(const SampleKey& o) const noexcept {
        return rel_id == o.rel_id && vals == o.vals;
    }
};

struct SampleKeyHash {
    size_t operator()(const SampleKey& k) const noexcept {
        size_t h = static_cast<size_t>(k.rel_id) * 0x9e3779b97f4a7c15ULL;
        for (const Term* t : k.vals) {
            size_t th = t ? static_cast<size_t>(t->hash_code()) : 0u;
            h ^= th + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
        }
        return h;
    }
};

struct IceSample {
    SampleId id = INVALID_SAMPLE;
    uint32_t rel_id = 0;
    std::vector<Term*> vals; // Canonical ground values in parent Theory
};

// Canonicalize a ground model value in parent Theory (Bool, Int, Real, ADT).
// Returns nullptr if non-ground or contains unsupported/leaked symbols.
Term* canonicalize_ground_val(Theory& th, Term* raw, Sort* expected_sort);

// Extract exact Rational from a canonical numeric Term (ConstantTerm or unary minus/div).
bool extract_ground_rational(const Term* t, Rational& out);

// Build canonical numeric Term from exact Rational for Int or Real sort.
Term* mk_numeric_const(Theory& th, const Rational& r, Sort* sort);

// =========================================================================
// Ground Horn Rules & ICE Learning Data Store
// =========================================================================

// Immutable record of a concrete Horn clause firing from Teacher or Assistant.
// Preserves exact body slot ordering for sound, shortest-depth ChcCounterexample
// reconstruction via forward BFS whenever the ICE sample store becomes inconsistent.
struct GroundRule {
    uint32_t clause_id = 0;
    std::vector<SampleId> body_samples; // Exact c.body slot order
    SampleId head_sample = INVALID_SAMPLE; // INVALID_SAMPLE for query clauses
};

// Active (simplified) implication constraint in ICE data:
//   (⋀_{s in lhs} s) => rhs   (or => false when rhs == INVALID_SAMPLE)
struct IceConstraint {
    std::vector<SampleId> lhs; // Deduplicated active unclassified LHS samples
    SampleId rhs = INVALID_SAMPLE;
    bool tautology = false;
};

enum class SampleClass : uint8_t {
    Unclassified = 0,
    Positive = 1,
    Negative = 2,
};

// Sample, constraint, and unit-propagation manager shared by Teacher and Learner.
// Supports fast cloning for per-round Learner scratch state and exact linear-time
// Horn-SAT legality checks (Dowling-Gallier forward closure).
class IceData {
public:
    explicit IceData(uint32_t num_rels);

    uint32_t num_rels() const noexcept { return static_cast<uint32_t>(pos_by_rel_.size()); }
    size_t num_samples() const noexcept { return samples_.size(); }
    const IceSample& sample(SampleId id) const noexcept { return samples_[id]; }

    SampleClass classification(SampleId id) const noexcept {
        return id < classes_.size() ? classes_[id] : SampleClass::Unclassified;
    }

    const std::vector<SampleId>& pos_of(uint32_t rel_id) const noexcept { return pos_by_rel_[rel_id]; }
    const std::vector<SampleId>& neg_of(uint32_t rel_id) const noexcept { return neg_by_rel_[rel_id]; }
    const std::vector<SampleId>& unc_of(uint32_t rel_id) const noexcept { return unc_by_rel_[rel_id]; }
    const std::vector<IceConstraint>& constraints() const noexcept { return constraints_; }
    const std::vector<uint32_t>& constraints_of(SampleId id) const noexcept { return sample_to_cstrs_[id]; }
    const std::vector<GroundRule>& ground_rules() const noexcept { return ground_rules_; }

    size_t total_pos() const noexcept { return total_pos_; }
    size_t total_neg() const noexcept { return total_neg_; }
    size_t total_constraints_added() const noexcept { return constraints_added_; }
    bool is_unsat() const noexcept { return unsat_; }

    // Intern a canonical ground sample (or return existing SampleId).
    SampleId intern_sample(uint32_t rel_id, std::vector<Term*> vals);

    // Add a concrete clause firing (fact, strict query, or implication).
    // Returns true if any new sample or constraint was added. Sets `unsat_` on contradiction.
    // `out_new_cstr_samples` (optional) receives unclassified samples from newly added/modified constraints
    // for the Assistant to probe.
    bool add_ground_rule(uint32_t clause_id,
                         const std::vector<SampleId>& body_samples,
                         SampleId head_sample,
                         std::vector<SampleId>* out_new_cstr_samples = nullptr);

    // Propagate all staged positive/negative assignments to a fixed point.
    // Returns false if a contradiction (`unsat_`) is discovered.
    bool propagate(std::vector<SampleId>* out_modded_samples = nullptr);

    // Exact Horn-SAT legality check (used by ICE Learner before closing a leaf or predicate).
    // Tests whether forcing every unclassified sample in `sids` to `positive` is consistent
    // with all current classified samples and active Horn constraints.
    bool can_force(std::span<const SampleId> sids, bool positive) const;

    // Commit forcing `sids` to `positive` in learner working data and propagate.
    // Returns false if inconsistent (caller should check `can_force` first).
    bool commit_force(std::span<const SampleId> sids, bool positive);

    // Force ALL currently unclassified samples of `rel_id` to `positive` if legal.
    bool try_force_all_pred(uint32_t rel_id, bool positive);

    // Compute HoIce implication degree of an unclassified sample (used in ICE entropy).
    double sample_degree(SampleId sid) const noexcept;

    // Reconstruct a sound, acyclic ChcCounterexample DAG via shortest-path forward BFS
    // over `ground_rules_` when `is_unsat()` is true.
    bool build_counterexample(const ChcProblem& prob, ChcCounterexample& out_cex) const;

private:
    bool stage_class(SampleId sid, SampleClass cls);
    void tautologize_cstr(uint32_t cid);
    void rebuild_unc_lists();

    std::vector<IceSample> samples_;
    std::unordered_map<SampleKey, SampleId, SampleKeyHash> sample_intern_;
    std::vector<SampleClass> classes_;

    std::vector<std::vector<SampleId>> pos_by_rel_;
    std::vector<std::vector<SampleId>> neg_by_rel_;
    std::vector<std::vector<SampleId>> unc_by_rel_;
    std::vector<uint8_t> in_unc_list_;

    std::vector<IceConstraint> constraints_;
    std::vector<std::vector<uint32_t>> sample_to_cstrs_;
    std::vector<GroundRule> ground_rules_;

    std::vector<std::pair<SampleId, SampleClass>> staged_;

    size_t total_pos_ = 0;
    size_t total_neg_ = 0;
    size_t constraints_added_ = 0;
    bool unsat_ = false;
};

// =========================================================================
// Projected Per-Predicate Data & ICE Entropy / Gain (HoIce CData)
// =========================================================================

struct IceCData {
    uint32_t rel_id = 0;
    std::vector<SampleId> pos;
    std::vector<SampleId> neg;
    std::vector<SampleId> unc;

    size_t total() const noexcept { return pos.size() + neg.size() + unc.size(); }
    bool empty() const noexcept { return total() == 0; }

    // Reclassify `unc` samples that have since been classified in `data`.
    void reclassify(const IceData& data);
};

// HoIce data-metric comparison for choosing the next predicate or DT branch:
// prioritizes nodes with more classified data (and fewer unclassified when tied).
int cmp_data_metrics(size_t cla1, size_t unc1, size_t cla2, size_t unc2) noexcept;

// Build initial projected IceCData for `rel_id` from `data`.
IceCData project_cdata(const IceData& data, uint32_t rel_id);

// =========================================================================
// Concrete Evaluator, Qualifier Mining & Synthesis
// =========================================================================

// Evaluate a Boolean qualifier term over `rel.canonical_params` on concrete sample `s`.
// Returns std::nullopt if evaluation is indeterminate (e.g. wrong-constructor selector, div-by-0).
std::optional<bool> eval_qual_on_sample(Theory& th,
                                        const RelSym& rel,
                                        Term* qual,
                                        const IceSample& sample);

// Evaluate an arbitrary term over `rel.canonical_params` on concrete sample `s`
// to a canonical ground Term*, or nullptr if indeterminate.
Term* eval_term_on_sample(Theory& th,
                          const RelSym& rel,
                          Term* term,
                          const IceSample& sample);

// Compute simple Shannon information gain (ignoring `unc`) for `qual` on `cdata`.
// Returns std::nullopt if `qual` does not strictly separate `pos ∪ neg`.
std::optional<double> compute_simple_gain(Theory& th,
                                          const RelSym& rel,
                                          const IceData& data,
                                          const IceCData& cdata,
                                          Term* qual);

// Compute modified HoIce ICE information gain (incorporating `unc` implication degrees).
// Returns std::nullopt if `qual` does not strictly reduce `cdata` on both branches.
std::optional<double> compute_ice_gain(Theory& th,
                                       const RelSym& rel,
                                       const IceData& data,
                                       const IceCData& cdata,
                                       Term* qual);

// Split `cdata` on `qual`: returns (q_true_data, q_false_data).
// Samples for which `qual` evaluates to std::nullopt are placed in BOTH children.
// `out_strict_progress` is true iff both children are strictly smaller than `cdata`.
std::pair<IceCData, IceCData> split_cdata(Theory& th,
                                          const RelSym& rel,
                                          const IceData& data,
                                          const IceCData& cdata,
                                          Term* qual,
                                          bool& out_strict_progress);

// Per-relation qualifier store (HoIce NuQuals) with mining, normalization, and deduplication.
class IceQualStore {
public:
    IceQualStore(const ChcProblem& prob, const IceConfig& cfg);

    // Populate initial qualifiers from signatures, clauses, Karr, intervals, and seeds.
    void mine_initial(const std::vector<RelAffineInvariant>* karr_invs,
                      const TimeoutHandler* timeout);

    // Normalize and insert a qualifier for `rel_id`. Returns true if newly inserted.
    bool insert(uint32_t rel_id, Term* qual);
    bool contains(uint32_t rel_id, Term* qual) const;

    const std::vector<Term*>& quals_of(uint32_t rel_id) const noexcept { return quals_[rel_id]; }
    size_t total_quals() const noexcept { return total_quals_; }

    // Canonicalize a qualifier term over `rel_id`'s canonical_params.
    Term* normalize_qual(uint32_t rel_id, Term* q) const;

    // Pick highest-gain mined qualifier for `(rel_id, cdata)`.
    // Early-returns if a qualifier achieves gain >= `pivot` (or >= 0.9999).
    std::optional<std::pair<Term*, double>> find_best_qual(
        uint32_t rel_id,
        const IceData& data,
        const IceCData& cdata,
        bool simple_gain,
        double pivot,
        std::mt19937_64& rng,
        const TimeoutHandler* timeout) const;

private:
    void mine_signature(uint32_t rel_id);
    void mine_clause(const HornClause& clause);
    void mine_arith_combinations(uint32_t rel_id, const std::vector<Term*>& atoms);

    const ChcProblem& prob_;
    Theory& th_;
    const IceConfig& cfg_;
    std::vector<std::vector<Term*>> quals_;
    std::vector<std::unordered_set<Term*, TermPtrHash, TermPtrEq>> qual_sets_;
    std::vector<std::unordered_set<TermVariable*>> param_sets_;
    size_t total_quals_ = 0;
};

// Sample-driven multi-level theory qualifier synthesizer (HoIce SynthSys: Int, Real, ADT).
// Invokes `callback(candidate_qual)` for each generated qualifier; stops early if callback returns true.
class IceSynth {
public:
    IceSynth(const ChcProblem& prob, const IceConfig& cfg);

    // Synthesize qualifiers separating `cdata` for `rel_id`.
    // Returns best `(qual, gain)` found, if any.
    std::optional<std::pair<Term*, double>> synthesize(
        uint32_t rel_id,
        const IceData& data,
        const IceCData& cdata,
        bool simple_gain,
        double gain_pivot_synth,
        IceQualStore& qual_store,
        uint32_t& synth_added_counter,
        const TimeoutHandler* timeout);

private:
    bool synth_sample_level(uint32_t rel_id,
                            const IceSample& sample,
                            uint32_t level,
                            const std::function<bool(Term*)>& emit);

    bool synth_arith_n_terms(const std::vector<std::pair<Term*, Rational>>& items,
                             Sort* sort,
                             size_t n_terms,
                             const std::function<bool(Term*)>& emit);

    bool synth_arith_scaled(const std::vector<std::pair<Term*, Rational>>& items,
                            Sort* sort,
                            const std::function<bool(Term*)>& emit);

    bool synth_adt(uint32_t rel_id,
                   const IceSample& sample,
                   const std::function<bool(Term*)>& emit);

    bool synth_strings(uint32_t rel_id,
                       const IceData& data,
                       const IceCData& cdata,
                       const std::function<bool(Term*)>& emit);

    void project_to_arith(uint32_t rel_id,
                          const IceSample& sample,
                          Sort* target_sort,
                          std::vector<std::pair<Term*, Rational>>& out);

    const ChcProblem& prob_;
    Theory& th_;
    const IceConfig& cfg_;
    bool has_size_fun_ = false;
    bool has_strings_ = false;
    std::vector<std::string> str_vocab_utf8_;
};

} // namespace helix::chc::ice_detail
