#pragma once

#include "dpll/dpll_atom.hpp"
#include "logic/rational.hpp"
#include "logic/term.hpp"

#include <cstdint>
#include <string>
#include <vector>

namespace helix {

class CCTerm;
class CCAppTerm;
class CCEquality;
class CClosure;
class LASharedTerm;

// Explanation edge in the proof forest of congruence closure (trivially copyable POD).
// External reasons (LinAr, Array, DT) are stored in CClosure's flat ext_reasons_arena_.
struct CCProofEdge {
    CCTerm* target = nullptr;     // next node toward root in proof tree
    Literal reason_lit;           // direct equality literal (null if congruence or external lemma)
    CCTerm* cong_a = nullptr;
    CCTerm* cong_b = nullptr;
    uint32_t ext_begin = 0;       // start offset in CClosure::ext_reasons_arena_
    uint32_t ext_len = 0;         // count in CClosure::ext_reasons_arena_
    uint32_t decide_level = 0;
    bool is_congruence = false;   // true if justified by congruence of two CCAppTerms
};

// Base node in the congruence closure graph (Nieuwenhuis-Oliveras proof-producing CC).
class CCTerm {
public:
    CCTerm(uint32_t id, Term* flat_term, bool is_app, uint32_t stack_level) noexcept
        : rep_(this), id_(id), flat_term_(flat_term), is_app_(is_app), stack_level_(stack_level) {}
    virtual ~CCTerm() = default;

    uint32_t id() const noexcept { return id_; }
    Term* flat_term() const noexcept { return flat_term_; }
    Sort* sort() const noexcept { return flat_term_->sort(); }
    bool is_app() const noexcept { return is_app_; }
    uint32_t stack_level() const noexcept { return stack_level_; }

    CCTerm* rep() const noexcept { return rep_; }
    void set_rep(CCTerm* r) noexcept { rep_ = r; }

    // Congruence closure members & parent lists
    std::vector<CCAppTerm*> parents;   // parent applications containing this term (or in its class)

    // Proof forest parent (directed edge toward proof root)
    CCProofEdge proof_parent;
    bool has_proof_parent() const noexcept { return proof_parent.target != nullptr; }

    // Pointer to corresponding LinAr shared term (if numeric and shared)
    LASharedTerm* shared_la = nullptr;
    bool is_shared = false;

    // Affine equality class metadata (OffsettedCCTerm): flat_term == affine_base + affine_offset
    CCTerm* affine_base = nullptr;
    Rational affine_offset = Rational::zero();

    // Equivalence class members (valid on representative only)
    std::vector<CCTerm*> members;

    // For array/datatype/model
    Term* model_val = nullptr;
    bool is_constructor_app = false;
    bool is_select_app = false;
    bool is_store_app = false;
    bool is_const_array = false;
    bool class_has_array_idx = false;
    uint32_t model_gen = 0;

    // Fast equality helpers
    inline CCAppTerm* as_app() noexcept;
    inline const CCAppTerm* as_app() const noexcept;

    uint32_t mark = 0;
    CCTerm* rep_;

protected:
    uint32_t id_;
    Term* flat_term_;
    bool is_app_;
    uint32_t stack_level_;
};

class CCBaseTerm : public CCTerm {
public:
    CCBaseTerm(uint32_t id, Term* flat_term, uint32_t stack_level) noexcept
        : CCTerm(id, flat_term, false, stack_level) {}
};

// Curried / N-ary application term in CC (we store FunctionSymbol* + CCTerm* args directly!)
class CCAppTerm : public CCTerm {
public:
    CCAppTerm(uint32_t id, Term* flat_term, FunctionSymbol* func,
              std::vector<CCTerm*> args, uint32_t stack_level)
        : CCTerm(id, flat_term, true, stack_level),
          func_(func), args_(std::move(args)) {}

    FunctionSymbol* func() const noexcept { return func_; }
    const std::vector<CCTerm*>& args() const noexcept { return args_; }
    size_t num_args() const noexcept { return args_.size(); }
    CCTerm* arg(size_t i) const noexcept { return args_[i]; }

    // Cached representative signature hash
    uint32_t sig_hash() const noexcept;
    bool same_signature(const CCAppTerm* other) const noexcept;

private:
    FunctionSymbol* func_;
    std::vector<CCTerm*> args_;
};

inline CCAppTerm* CCTerm::as_app() noexcept { return static_cast<CCAppTerm*>(this); }
inline const CCAppTerm* CCTerm::as_app() const noexcept { return static_cast<const CCAppTerm*>(this); }

// Equality atom between two CCTerms (a = b).
class CCEquality : public DPLLAtom {
public:
    CCEquality(CCTerm* lhs, CCTerm* rhs, uint32_t stack_level, Term* smt_term) noexcept
        : DPLLAtom(AtomKind::CCEquality, stack_level,
                   static_cast<int32_t>(lhs->id() * 0x9e3779b1u ^ rhs->id())),
          lhs_(lhs), rhs_(rhs), smt_term_(smt_term) {}

    CCTerm* lhs() const noexcept { return lhs_; }
    CCTerm* rhs() const noexcept { return rhs_; }
    Term* get_smt_formula(Theory&) override { return smt_term_; }
    Term* smt_term() const noexcept { return smt_term_; }
    std::string to_string() const override;

    // Optional LinAr twin equality (for Nelson-Oppen equality propagation)
    DPLLAtom* la_eq = nullptr;

    // Lazy negative propagation metadata (valid while neg lit is live on DPLL trail)
    uint32_t prop_diseq_idx = UINT32_MAX;
    bool prop_diseq_swapped = false;
    CCTerm* prop_distinct_a = nullptr;
    CCTerm* prop_distinct_b = nullptr;

private:
    CCTerm* lhs_;
    CCTerm* rhs_;
    Term* smt_term_;
};

// Proof annotation for CC lemmas (transitivity, congruence, reflexivity, array, dt)
class CCAnnotation : public IAnnotation {
public:
    enum class Kind : uint8_t { Congruence, Transitivity, Array, DataType };

    // Proof-level weak-equivalence / congruence path segment (Christ-Hoenicke-Nutz / Hoenicke-Schindler).
    struct WeakPathSegment {
        std::vector<Term*> terms;      // array terms a_0, a_1, ..., a_k along the path
        std::vector<Term*> store_idxs; // size = k; store index for store edge, nullptr for CC equality edge
        Term* weak_idx = nullptr;      // non-null for weak-i paths (every store_idx != weak_idx)
    };

    CCAnnotation(Kind kind, std::string_view rule, std::vector<Term*> terms = {})
        : kind_(kind), rule_(rule), terms_(std::move(terms)) {}

    Kind kind() const noexcept { return kind_; }
    const std::string& rule() const noexcept { return rule_; }
    const std::vector<Term*>& terms() const noexcept { return terms_; }
    void add_path(WeakPathSegment seg) { paths_.push_back(std::move(seg)); }
    const std::vector<WeakPathSegment>& paths() const noexcept { return paths_; }
    bool is_cc() const noexcept override { return true; }
    std::string to_string() const override { return rule_; }

private:
    Kind kind_;
    std::string rule_;
    std::vector<Term*> terms_;
    std::vector<WeakPathSegment> paths_;
};

} // namespace helix
