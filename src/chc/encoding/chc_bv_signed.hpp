#pragma once

#include "chc/encoding/chc_bv_encoding.hpp"
#include "chc/chc_clause.hpp"
#include "chc/chc_preprocessor.hpp"
#include "util/timeout.hpp"

#include <cstdint>
#include <functional>
#include <memory>
#include <string>
#include <tuple>
#include <unordered_map>
#include <vector>

namespace helix::chc {

struct BvSignedProfile {
    uint32_t signed_ops = 0;
    uint32_t unsigned_ops = 0;
    uint32_t signed_neg_consts = 0;
    uint32_t bitwise_ops = 0;
    uint32_t extract_concat_ops = 0;
    uint32_t nonconst_mul = 0;
    uint32_t nonconst_div = 0;
    uint32_t max_bv_width = 0;
    uint32_t max_rel_bv_bits = 0;
    bool has_compound_bv = false; // BV inside Array or Datatype sort
    bool signed_dominant = false;
    bool no_overflow_eligible = false;
};

enum class BvSignedMode : uint8_t {
    NoOverflow = 0,  // Fast signed LIA relaxation (verified sound against exact BV)
    ExactModulo = 1, // Exact signed modular arithmetic on [-2^(w-1), 2^(w-1)-1]
};

// Persistent per-solve cache so geometric escalation rounds (Round 1..6) never
// re-encode or re-preprocess the same BV problem and keep cross-round lemmas/predicates!
struct BvSignedSession {
    bool nof_initialized = false;
    bool nof_failed_verify = false;
    BvEncodeResult nof_enc;
    std::unique_ptr<PreprocResult> nof_pp;
    const ChcProblem* nof_target = nullptr;
    bool nof_used_pp = false;
    std::unordered_map<uint32_t, std::vector<Term*>> nof_cegar_preds;
    std::unordered_map<uint32_t, std::vector<Term*>> nof_spacer_lemmas;

    bool exact_initialized = false;
    BvEncodeResult exact_enc;
    std::unique_ptr<PreprocResult> exact_pp;
    const ChcProblem* exact_target = nullptr;
    bool exact_used_pp = false;
    std::unordered_map<uint32_t, std::vector<Term*>> exact_cegar_preds;
    std::unordered_map<uint32_t, std::vector<Term*>> exact_spacer_lemmas;
};

// Word-level Signed BitVector-to-Int CHC encoder supporting:
//  - Phase 1A: No-overflow signed LIA fast-path with mandatory exact-BV model & CEX verification
//  - Phase 1B + Phase 2: Exact signed-domain [-2^(w-1), 2^(w-1)-1] modular encoding with full
//    BV operator coverage (signed/unsigned comparisons, sign_extend, zero_extend, extract, concat,
//    div/rem/mod, shifts, constant-mask bitwise lowering, lazy UF/bit-decomp refinement) and
//    overflow-free sign_extend-widened pure-BV invariant back-translation.
class ChcBvSigned {
public:
    using IntSolverFn = std::function<std::tuple<LBool, ChcSolution, ChcCounterexample>(
        const ChcProblem& int_prob,
        bool prefer_cegar,
        const TimeoutHandler* slice_tmo,
        std::unordered_map<uint32_t, std::vector<Term*>>& shared_cegar_preds,
        std::unordered_map<uint32_t, std::vector<Term*>>& shared_spacer_lemmas)>;

    static BvSignedProfile analyze_profile(const ChcProblem& orig);

    static BvEncodeResult encode(const ChcProblem& orig, BvSignedMode mode);

    // Run two-tier signed word-level BV-to-LIA pipeline:
    //  1) If eligible: NoOverflow signed LIA + CHC preprocessing + mandatory exact-BV verification
    //  2) Fallback: ExactModulo signed LIA + lazy UF/bit-decomp refinement + exact-BV verification
    static std::tuple<LBool, ChcSolution, ChcCounterexample> solve_with_refinement(
        const ChcProblem& orig,
        const BvSignedProfile& profile,
        const IntSolverFn& int_solver,
        bool preprocess_int = true,
        const TimeoutHandler* timeout = nullptr,
        const std::string& sat_solver = "auto",
        uint32_t max_uf_refinements = 24,
        BvSignedSession* session = nullptr);

    // Convert a signed-domain Int formula over lifted BV variables back into a valid pure-BV formula
    // using overflow-free sign_extend widening.
    static Term* translate_signed_int_formula_to_bv(
        Theory& th,
        Term* int_formula,
        const std::unordered_map<TermVariable*, std::pair<TermVariable*, uint32_t>>& int_to_bv_var);
};

} // namespace helix::chc
