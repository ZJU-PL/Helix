#pragma once

#include "chc/chc_clause.hpp"

#include <cstdint>
#include <optional>
#include <span>
#include <string>
#include <string_view>

namespace helix::chc {

// =========================================================================
// CHC Engine Capability Contract & Problem Feature Classification
//
// Single source of truth governing:
//   1. Theory / structural applicability (both single-engine and portfolio),
//   2. Preprocessing & encoding expectations per engine,
//   3. Cross-engine hint-sharing compatibility boundaries.
// =========================================================================

enum class ChcEngineId : uint8_t {
    Spacer = 0,
    Cegar,
    Kind,
    Tpa,
    BitIc3,
    Quic3,
    Ice,
    Symex,
    SymAbs,
    Count
};

enum class ChcPreprocMode : uint8_t {
    Full = 0,        // Standard preprocessing (inlining, slicing, array-split, ADT expand)
    ArrayPreserving, // Lightweight preprocessing with array-split disabled (Quic3)
};

enum class ChcHintCaps : uint8_t {
    None              = 0,
    QfPreds           = 1u << 0, // Quantifier-free predicate / qualifier atoms (CEGAR, ICE, Karr)
    VerifiedInductive = 1u << 1, // Proven globally 1-inductive (INF_LEVEL) QF lemmas (Spacer)
    FrameLemmas       = 1u << 2, // Spacer frame lemmas harvestable into QF predicates
};

constexpr ChcHintCaps operator|(ChcHintCaps a, ChcHintCaps b) noexcept {
    return static_cast<ChcHintCaps>(static_cast<uint8_t>(a) | static_cast<uint8_t>(b));
}

constexpr bool has_hint_cap(ChcHintCaps caps, ChcHintCaps flag) noexcept {
    return (static_cast<uint8_t>(caps) & static_cast<uint8_t>(flag)) != 0;
}

struct ChcProblemFeatures {
    // Theory & structural traits
    bool is_linear = true;
    bool has_bv = false;
    bool has_arrays = false;
    bool has_datatypes = false;
    bool has_reals = false;
    bool has_ints = false;
    bool has_strings = false;
    bool has_bg_funs = false;
    bool has_non_size_bg_funs = false; // Uninterpreted bg_funs other than `_size`
    bool has_uninterp_sort = false;
    bool has_div_mod = false;
    bool has_nonlinear_arith = false;
    bool has_nonlinear_bv_op = false;
    bool has_nonlinear_bv_or_let = false;

    // Quantifier traits (separating relational-clause quantifiers from pure background axioms)
    bool has_rel_clause_quantifiers = false;     // Quantifier inside a clause with head or body
    bool has_quantified_bg_axioms = false;       // Quantifier in a 0-body, no-head pure bg assertion
    bool rel_quantifiers_top_forall_only = true; // All rel-clause quantifiers are top-level `forall` conjuncts

    // Derived routing & transition-system traits
    bool has_acyclic_helpers_only = false; // Nonlinear only via acyclic non-recursive helpers (LinearTS eligible)
    bool pure_bool = false;
    bool pure_lia_lin = false;
    bool pure_lra_lin = false;
    bool linear_modulo_helpers = false;    // Pure LIA/LRA/Bool transition system modulo acyclic helpers
    bool large_lia_lin = false;
    bool spacer_first = false;

    uint32_t num_rels = 0;
    uint32_t num_clauses = 0;
    uint32_t max_arity = 0;
    uint32_t total_arity = 0;
    uint32_t total_dag_nodes = 0;

    bool has_any_quantifiers() const noexcept {
        return has_rel_clause_quantifiers || has_quantified_bg_axioms;
    }
};

struct ChcEngineContract {
    ChcEngineId id = ChcEngineId::Spacer;
    std::string_view name;

    // 1. Input theory & structural capability matrix (hard applicability boundary)
    bool supports_lia = false;
    bool supports_lra = false;
    bool supports_strings = false;
    bool supports_bv_native = false;
    bool supports_bv_via_int = false;
    bool supports_arrays = false;
    bool supports_datatypes = false;
    bool supports_bg_funs = false;
    bool supports_uninterp_sort = false;
    bool supports_nonlinear_clauses = false;
    bool supports_acyclic_helper_ts = false;      // Nonlinearity limited to acyclic helpers (LinearTS)
    bool supports_quantified_constraints = false; // Quantifiers inside relational clause constraints

    // 2. Preprocessing & encoding contract
    ChcPreprocMode preproc_mode = ChcPreprocMode::Full;
    bool bypasses_bv_to_int = false;

    // 3. Cooperation & hint-sharing contract
    ChcHintCaps produces_hints = ChcHintCaps::None;
    ChcHintCaps consumes_hints = ChcHintCaps::None;
    bool supports_resumable_session = false;

    // 4. Output & verification guarantees
    bool outputs_quantified_invariants = false;
    bool requires_external_verification = true;
};

struct ChcApplicability {
    bool applicable = true;
    std::string reason;
};

std::optional<ChcEngineId> parse_engine_id(std::string_view name) noexcept;
std::string_view engine_id_name(ChcEngineId id) noexcept;

const ChcEngineContract& engine_contract(ChcEngineId id) noexcept;
std::span<const ChcEngineContract> all_engine_contracts() noexcept;

// Compute unified problem feature profile (theories, linearity, SCC helper check, quantifiers).
ChcProblemFeatures analyze_problem_features(const ChcProblem& prob);

// Check static contract applicability of engine `id` on `pf`.
// (`bv_encoding_native = true` when user forces `:chc.bv-encoding native`.)
ChcApplicability check_engine_contract(ChcEngineId id,
                                       const ChcProblemFeatures& pf,
                                       bool bv_encoding_native = false);

// Check whether cross-engine hint sharing from `producer` to `consumer` is permitted
// under the capability contracts and problem features.
bool can_share_hints(ChcEngineId producer,
                     ChcEngineId consumer,
                     const ChcProblemFeatures& pf) noexcept;

// Check whether `ChcPreprocessor` can safely run on `pf` (skipped on quantified clauses).
bool can_run_preprocessor(const ChcProblemFeatures& pf) noexcept;

} // namespace helix::chc
