#pragma once

#include "chc/chc_clause.hpp"
#include "theory/strings/automata_elim.hpp"
#include "theory/strings/sft_solver.hpp"
#include "theory/strings/symbolic_derive.hpp"
#include "theory/strings/unicode_string.hpp"

#include <cstdint>
#include <optional>
#include <vector>

namespace helix::chc {

// Exact automata / SFT / concat / contextual-rewrite teacher for pure-string
// unary-relation Horn clauses.
//
// Compiles each clause once against a caller-owned SymbolicDerive (or its own).
// Within its product-state budget, exact clauses return ONLY Included or
// Counterexample (shortest concrete tuples) — zero SMT solver calls and zero UNKNOWNs.
// Clauses outside the recognized fragment (e.g., Int/str.len coupling, duplicating
// word equations like Mx -> Mxx, multi-column relations) classify as FallbackSmt.
class ChcStrExactTeacher {
public:
    enum class ClauseKind : uint8_t {
        FallbackSmt = 0,
        ExactFact = 1,
        ExactQuery = 2,
        ExactSftStep = 3,
        ExactConcatStep = 4,
        ExactRewriteStep = 5,
        ExactSameVarImplication = 6, // P1(x) /\ ... /\ Pr(x) /\ x in R_g => Q(x)
        ExactDupStep = 7,            // P(pre ++ x ++ suf) => Q(pre ++ x ++ mid ++ x ++ suf)
        ExactDisjunction = 8,        // Conjunctive split of top-level (or ...) in premise
    };

    struct CheckResult {
        enum class Status : uint8_t {
            Included = 0,
            Counterexample = 1,
            Unknown = 2,
            Fallback = 3,
        };

        Status status = Status::Fallback;
        std::vector<strings::UString> body_words; // 1 word per clause.body slot
        std::optional<strings::UString> head_word; // present iff clause.head.has_value()
    };

    explicit ChcStrExactTeacher(const ChcProblem& prob,
                                uint32_t max_product_states = 4096);

    strings::SymbolicDerive& derive() noexcept { return derive_; }
    const strings::SymbolicDerive& derive() const noexcept { return derive_; }

    ClauseKind clause_kind(uint32_t cid) const noexcept {
        return cid < compiled_.size() ? compiled_[cid].kind : ClauseKind::FallbackSmt;
    }

    bool is_exact(uint32_t cid) const noexcept {
        return clause_kind(cid) != ClauseKind::FallbackSmt;
    }

    bool has_any_exact() const noexcept { return num_exact_ > 0; }
    bool all_exact() const noexcept { return num_exact_ == compiled_.size(); }
    size_t num_exact() const noexcept { return num_exact_; }
    size_t num_fallback() const noexcept { return compiled_.size() - num_exact_; }

    // Compile a ground Term* (expanding let bindings) to ReId using this teacher's derive_.
    strings::ReId compile_regex_term(Term* re_term);

    // Check one clause under a map from rel_id -> ReId (kInvalidRe = unknown/non-regular relation).
    CheckResult check_clause(uint32_t cid,
                             const std::vector<strings::ReId>& rel_res,
                             uint32_t max_product_states = 0);

    // Helper: try to extract a unary relation's exact ReId from a ChcSolution invariant body.
    // Supports (str.in_re p R), (str.in.re p R), (= p "c"), (not ...), (and ...), (or ...),
    // (str.contains p "c"), (str.prefixof "c" p), (str.suffixof "c" p), true, false.
    strings::ReId compile_rel_invariant(uint32_t rel_id, Term* body);

private:
    struct RewriteStepData {
        strings::ReId src_guard = strings::kReAll;
        strings::ReId dst_guard = strings::kReAll;
        std::vector<strings::RewriteSegSpec> segs;
        std::vector<strings::UString> lhs_lits;
        std::vector<strings::UString> rhs_lits;
    };

    struct ConcatStepData {
        strings::ReId a_guard = strings::kReAll;
        strings::ReId b_guard = strings::kReAll;
        strings::ReId dst_guard = strings::kReAll;
        // z = pre ++ x ++ mid ++ y ++ suf
        strings::UString pre;
        strings::UString mid;
        strings::UString suf;
        bool swapped = false; // true if z = pre ++ y ++ mid ++ x ++ suf
    };

    struct DupStepData {
        strings::ReId src_guard = strings::kReAll;
        strings::ReId dst_guard = strings::kReAll;
        strings::ReId var_guard = strings::kReAll;
        strings::UString lhs_pre;
        strings::UString lhs_suf;
        strings::UString rhs_pre;
        strings::UString rhs_mid;
        strings::UString rhs_suf;
    };

    struct CompiledClause {
        ClauseKind kind = ClauseKind::FallbackSmt;
        // ExactFact:
        strings::ReId fact_re = strings::kReNone;
        // ExactQuery:
        bool query_shared_var = false;
        strings::ReId query_re = strings::kReAll; // for single or shared-var query
        bool query_is_concat = false;            // 2-body distinct vars with z = x ++ y in R_z
        ConcatStepData query_concat;
        // ExactSameVarImplication:
        strings::ReId same_var_guard = strings::kReAll;
        // ExactSftStep:
        strings::ReId sft_src_guard = strings::kReAll;
        strings::ReId sft_dst_guard = strings::kReAll;
        std::optional<strings::KmpSft> sft;
        // ExactConcatStep:
        ConcatStepData concat;
        // ExactRewriteStep:
        RewriteStepData rewrite;
        // ExactDupStep:
        DupStepData dup;
        // ExactDisjunction:
        std::vector<CompiledClause> sub_clauses;
    };

    CompiledClause compile_clause(const HornClause& c);
    CompiledClause compile_clause_with_constraint(const HornClause& c, Term* constr, uint32_t split_depth);
    CheckResult check_compiled(const HornClause& c,
                               const CompiledClause& cc,
                               const std::vector<strings::ReId>& rel_res,
                               uint32_t budget);
    bool is_unary_string_rel(uint32_t rel_id) const noexcept;

    const ChcProblem& prob_;
    Theory& th_;
    strings::SymbolicDerive derive_;
    uint32_t default_max_product_states_ = 4096;
    std::vector<CompiledClause> compiled_;
    size_t num_exact_ = 0;
};

} // namespace helix::chc
