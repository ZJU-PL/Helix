#pragma once

#include "logic/term.hpp"
#include "logic/theory.hpp"

#include <atomic>
#include <cstdint>
#include <limits>
#include <span>
#include <string>
#include <vector>

namespace helix {

class Clause;
class DPLLAtom;
class ProofNode;
class IAnnotation;

// A signed literal: atom with polarity (positive = +1, negative = -1).
// Pointer-sized compact value type (zero heap allocation!).
class Literal {
public:
    Literal() noexcept : ptr_and_sign_(0) {}
    Literal(DPLLAtom* atom, bool negated) noexcept
        : ptr_and_sign_(reinterpret_cast<uintptr_t>(atom) | (negated ? 1ULL : 0ULL)) {}

    bool is_null() const noexcept { return (ptr_and_sign_ & ~1ULL) == 0; }
    bool is_negated() const noexcept { return (ptr_and_sign_ & 1ULL) != 0; }
    bool is_positive() const noexcept { return !is_negated(); }
    int get_sign() const noexcept { return is_negated() ? -1 : 1; }
    DPLLAtom* get_atom() const noexcept {
        return reinterpret_cast<DPLLAtom*>(ptr_and_sign_ & ~1ULL);
    }
    Literal negate() const noexcept {
        if ((ptr_and_sign_ & ~1ULL) == 0) return Literal();
        Literal r;
        r.ptr_and_sign_ = ptr_and_sign_ ^ 1ULL;
        return r;
    }

    Term* get_smt_formula(Theory& theory) const;

    bool operator==(const Literal& o) const noexcept { return ptr_and_sign_ == o.ptr_and_sign_; }
    bool operator!=(const Literal& o) const noexcept { return ptr_and_sign_ != o.ptr_and_sign_; }
    bool operator<(const Literal& o) const noexcept { return ptr_and_sign_ < o.ptr_and_sign_; }

    uintptr_t raw() const noexcept { return ptr_and_sign_; }

private:
    uintptr_t ptr_and_sign_;
};

struct LiteralHash {
    size_t operator()(const Literal& l) const noexcept {
        uint64_t x = l.raw();
        x ^= x >> 33; x *= 0xff51afd7ed558ccdULL;
        x ^= x >> 33; x *= 0xc4ceb9fe1a85ec53ULL;
        x ^= x >> 33;
        return static_cast<size_t>(x);
    }
};

enum class AtomKind : uint8_t {
    BooleanVar,
    NamedAtom,
    CCEquality,
    BoundConstraint,
    LAEquality,
    QuantifiedAtom,
};

// Base class for all propositional & theory atoms inside DPLLEngine.
class alignas(8) DPLLAtom {
public:
    static constexpr int32_t UNDECIDED = -1;
    static constexpr int32_t TRUE_STATUS = 1;
    static constexpr int32_t FALSE_STATUS = 0;

    DPLLAtom(AtomKind kind, uint32_t assertion_stack_level, int32_t hash) noexcept
        : kind_(kind), assertion_stack_level_(assertion_stack_level), hash_(hash),
          seq_id_(next_seq_id()) {}
    virtual ~DPLLAtom() = default;

    AtomKind kind() const noexcept { return kind_; }
    uint32_t assertion_stack_level() const noexcept { return assertion_stack_level_; }
    int32_t hash_code() const noexcept { return hash_; }
    uint64_t seq_id() const noexcept { return seq_id_; }

    // Polarity-aware cached Literal accessors
    Literal get_pos_lit() noexcept { return Literal(this, false); }
    Literal get_neg_lit() noexcept { return Literal(this, true); }

    // SMT formula representation
    virtual Term* get_smt_formula(Theory& theory) = 0;
    virtual std::string to_string() const;

    // DPLL state (owned/mutated by DPLLEngine)
    int32_t decide_status = 0;         // 0 = undecided, +1 = pos true, -1 = neg true
    int32_t decide_level = -1;         // decision level when assigned
    int32_t stack_position = -1;       // index on trail
    Clause* explanation = nullptr;     // unit/reason clause (nullptr if decision)
    double activity = 0.0;
    bool preferred_sign = false;       // false => pos, true => neg
    bool in_queue = false;
    int32_t heap_index = -1;
    int32_t index_in_engine = -1;      // unique dense index in DPLLEngine
    uint32_t mark = 0;                 // scratch mark for conflict analysis / proofs
    uint32_t dedup_mark = 0;           // dedicated mark for clause deduplication

    // Flat binary watch entry (avoids swap/compaction overhead of general 2WL)
    struct BinWatch {
        Literal other;
        Clause* cls;
    };
    std::vector<BinWatch> pos_bin_watchers;
    std::vector<BinWatch> neg_bin_watchers;

    // Watch lists stored flat on atom for cache locality!
    std::vector<Clause*> pos_watchers;
    std::vector<Clause*> neg_watchers;

    std::vector<BinWatch>& bin_watchers_for_false_lit(Literal false_lit) noexcept {
        return false_lit.is_negated() ? neg_bin_watchers : pos_bin_watchers;
    }
    std::vector<Clause*>& watchers_for_false_lit(Literal false_lit) noexcept {
        return false_lit.is_negated() ? neg_watchers : pos_watchers;
    }

    // Helper: is lit currently true / false / undecided?
    bool is_true(Literal lit) const noexcept {
        return decide_status == (lit.is_negated() ? -1 : 1);
    }
    bool is_false(Literal lit) const noexcept {
        return decide_status == (lit.is_negated() ? 1 : -1);
    }
    bool is_undecided() const noexcept { return decide_status == 0; }

private:
    static uint64_t next_seq_id() noexcept {
        static std::atomic<uint64_t> counter{1};
        return counter.fetch_add(1, std::memory_order_relaxed);
    }

    AtomKind kind_;
    uint32_t assertion_stack_level_;
    int32_t hash_;
    uint64_t seq_id_;
};

class BooleanVarAtom : public DPLLAtom {
public:
    BooleanVarAtom(uint32_t id, uint32_t stack_level, Term* smt_term) noexcept
        : DPLLAtom(AtomKind::BooleanVar, stack_level, static_cast<int32_t>(id * 0x9e3779b1u)),
          id_(id), smt_term_(smt_term) {}

    uint32_t id() const noexcept { return id_; }
    Term* get_smt_formula(Theory&) override { return smt_term_; }
    Term* smt_term() const noexcept { return smt_term_; }

private:
    uint32_t id_;
    Term* smt_term_;
};

class NamedAtom : public DPLLAtom {
public:
    NamedAtom(Term* smt_term, uint32_t stack_level) noexcept
        : DPLLAtom(AtomKind::NamedAtom, stack_level, static_cast<int32_t>(smt_term->hash_code())),
          smt_term_(smt_term) {}

    Term* get_smt_formula(Theory&) override { return smt_term_; }
    Term* smt_term() const noexcept { return smt_term_; }

private:
    Term* smt_term_;
};

inline Term* Literal::get_smt_formula(Theory& theory) const {
    Term* f = get_atom()->get_smt_formula(theory);
    return is_negated() ? theory.mk_not(f) : f;
}

// Abstract annotation for theory lemmas / asserted source clauses (used by proofs & interpolants).
class IAnnotation {
public:
    virtual ~IAnnotation() = default;
    virtual std::string to_string() const { return ""; }
    virtual Term* to_term(Theory& theory, Clause* clause) const { return theory.true_term(); }
    virtual bool is_source() const noexcept { return false; }
    virtual bool is_cc() const noexcept { return false; }
    virtual bool is_la() const noexcept { return false; }
    virtual bool is_eq() const noexcept { return false; }
    virtual bool is_quant() const noexcept { return false; }
    virtual bool is_tautology() const noexcept { return false; }
    virtual bool is_resolute_proof() const noexcept { return false; }
};

class SourceAnnotation : public IAnnotation {
public:
    explicit SourceAnnotation(std::string_view name, Term* orig_formula = nullptr)
        : name_(name), orig_formula_(orig_formula) {}
    const std::string& name() const noexcept { return name_; }
    Term* orig_formula() const noexcept { return orig_formula_; }
    bool is_source() const noexcept override { return true; }
    std::string to_string() const override { return name_; }

private:
    std::string name_;
    Term* orig_formula_;
};

class TautologyAnnotation : public IAnnotation {
public:
    explicit TautologyAnnotation(std::string_view rule) : rule_(rule) {}
    const std::string& rule() const noexcept { return rule_; }
    bool is_tautology() const noexcept override { return true; }
    std::string to_string() const override { return rule_; }

private:
    std::string rule_;
};

// Stores an explicit frontend Resolute proof term (derived directly from original
// `(assert ...)` terms by Clausifier) so ProofMode::FULL does not fall back to
// flat `(assume <cnf-clause>)` leaves.
class ResoluteProofAnnotation : public IAnnotation {
public:
    explicit ResoluteProofAnnotation(Term* proof_term) : proof_term_(proof_term) {}
    Term* proof_term() const noexcept { return proof_term_; }
    bool is_resolute_proof() const noexcept override { return true; }
    std::string to_string() const override { return "resolute"; }

private:
    Term* proof_term_;
};

// Proof DAG nodes stored on Clauses when proof/core/interpolant mode is enabled.
enum class ProofNodeKind : uint8_t { Leaf, Resolution };

class ProofNode {
public:
    virtual ~ProofNode() = default;
    virtual ProofNodeKind kind() const noexcept = 0;
    virtual bool is_leaf() const noexcept { return kind() == ProofNodeKind::Leaf; }
    virtual bool is_resolution() const noexcept { return kind() == ProofNodeKind::Resolution; }
};

class LeafNode : public ProofNode {
public:
    static constexpr int NO_ANNOTATION = 0;
    static constexpr int ASSUMPTION    = 1;
    static constexpr int ASSERTED      = 2;
    static constexpr int THEORY_LEMMA  = 3;
    static constexpr int TAUTOLOGY      = 4;
    static constexpr int QUANT_INST     = 5;
    static constexpr int RESOLUTE_PROOF = 6;

    LeafNode(int leaf_kind, const IAnnotation* annot, std::vector<Literal> lits = {})
        : leaf_kind_(leaf_kind), annot_(annot), lits_(std::move(lits)) {}

    ProofNodeKind kind() const noexcept override { return ProofNodeKind::Leaf; }
    int leaf_kind() const noexcept { return leaf_kind_; }
    const IAnnotation* annotation() const noexcept { return annot_; }
    const std::vector<Literal>& literals() const noexcept { return lits_; }
    bool is_from_assertion() const noexcept { return leaf_kind_ == ASSERTED; }
    bool is_from_theory() const noexcept { return leaf_kind_ == THEORY_LEMMA; }
    bool is_assumption() const noexcept { return leaf_kind_ == ASSUMPTION; }

private:
    int leaf_kind_;
    const IAnnotation* annot_;
    std::vector<Literal> lits_;
};

struct ResolutionStep {
    Literal pivot;
    Clause* secondary = nullptr;
};

class ResolutionNode : public ProofNode {
public:
    ResolutionNode(Clause* primary, std::vector<ResolutionStep> steps)
        : primary_(primary), steps_(std::move(steps)) {}

    ProofNodeKind kind() const noexcept override { return ProofNodeKind::Resolution; }
    Clause* primary() const noexcept { return primary_; }
    const std::vector<ResolutionStep>& steps() const noexcept { return steps_; }

private:
    Clause* primary_;
    std::vector<ResolutionStep> steps_;
};

// A Clause in the CDCL engine.
class Clause {
public:
    Clause(std::vector<Literal> lits, uint32_t stack_level, bool is_learnt = false,
           const ProofNode* proof = nullptr)
        : lits_(std::move(lits)), stack_level_(stack_level),
          learnt_(is_learnt), proof_(proof) {}

    ~Clause() = default;

    std::span<Literal> literals() noexcept { return lits_; }
    std::span<const Literal> literals() const noexcept { return lits_; }
    size_t size() const noexcept { return lits_.size(); }
    bool empty() const noexcept { return lits_.empty(); }
    Literal& operator[](size_t i) noexcept { return lits_[i]; }
    const Literal& operator[](size_t i) const noexcept { return lits_[i]; }

    uint32_t stack_level() const noexcept { return stack_level_; }
    bool is_learnt() const noexcept { return learnt_; }
    bool is_deleted() const noexcept { return deleted_; }
    void set_deleted(bool d) noexcept { deleted_ = d; }
    bool is_kept() const noexcept { return kept_; }
    void set_kept(bool k) noexcept { kept_ = k; }

    double activity = 0.0;
    uint32_t lbd = 0;
    int32_t used_times = 0;

    const ProofNode* proof() const noexcept { return proof_; }
    void set_proof(const ProofNode* p) noexcept { proof_ = p; }
    const IAnnotation* annotation = nullptr;
    const SourceAnnotation* source_annot = nullptr; // quick access for unsat core
    Term* proof_term = nullptr;                     // cached Resolute/proof term
    std::vector<uint32_t> core_ids;                 // sorted unique core assertion IDs (empty if no core tracking)

    // Exact 2-watched literal indices are always 0 and 1 (when size >= 2).
    Literal watcher0() const noexcept { return lits_[0]; }
    Literal watcher1() const noexcept { return lits_[1]; }

    void swap_lits(size_t i, size_t j) noexcept {
        std::swap(lits_[i], lits_[j]);
    }

    Term* to_smt_formula(Theory& theory) const;
    std::string to_string() const;

private:
    std::vector<Literal> lits_;
    uint32_t stack_level_;
    bool learnt_ = false;
    bool deleted_ = false;
    bool kept_ = false;
    const ProofNode* proof_ = nullptr;
};

} // namespace helix
