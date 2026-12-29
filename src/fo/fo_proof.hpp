#pragma once

#include "fo/fo_clause.hpp"
#include "fo/fo_term.hpp"

#include <cstdint>
#include <string>
#include <string_view>
#include <vector>

namespace helix::fo {

constexpr uint32_t kNoProofStep = 0u;
constexpr uint32_t kNoOriginIdx = 0xFFFFFFFFu;

struct FoProofStep {
    uint32_t id = 0;                       // 1-based monotonic step ID
    std::string rule_name;                 // Lowercase TSTP inference rule name ("axiom" for leaves)
    std::vector<uint32_t> parent_ids;      // Sorted unique 1-based parent step IDs (all < id)
    std::vector<FoLit> lits;               // Populated lazily during solve; cleared on finalization
    std::string tptp_clause_text;          // Valid TPTP CNF clause text (or "$false")
    uint32_t origin_assert_idx = kNoOriginIdx;
    bool has_custom_text = false;
};

// Finalized minimal backward-reachable derivation DAG stored on FoSolver after UNSAT.
class FoProofTrace {
public:
    bool empty() const noexcept { return steps_.empty() || refutation_id_ == kNoProofStep; }
    void clear() noexcept {
        steps_.clear();
        refutation_id_ = kNoProofStep;
    }

    const std::vector<FoProofStep>& steps() const noexcept { return steps_; }
    uint32_t refutation_id() const noexcept { return refutation_id_; }

    // Emit the minimal reachable derivation DAG in valid TSTP format.
    std::string format_tstp(std::string_view problem_name = "helix_problem") const;

private:
    friend class FoProofRecorder;
    std::vector<FoProofStep> steps_;
    uint32_t refutation_id_ = kNoProofStep;
};

// Lightweight proof-skeleton recorder instantiated ONLY when `FoConfig::enable_proof_trace` is true.
class FoProofRecorder {
public:
    uint32_t record_axiom(const std::vector<FoLit>& lits,
                          uint32_t origin_assert_idx = kNoOriginIdx);

    uint32_t record_step(std::string rule_name,
                         std::vector<uint32_t> parent_ids,
                         const std::vector<FoLit>& lits,
                         uint32_t origin_assert_idx = kNoOriginIdx);

    uint32_t record_custom_step(std::string rule_name,
                                std::vector<uint32_t> parent_ids,
                                std::string tptp_text,
                                uint32_t origin_assert_idx = kNoOriginIdx);

    void set_refutation(uint32_t step_id) noexcept { refutation_id_ = step_id; }
    uint32_t refutation_id() const noexcept { return refutation_id_; }
    bool step_is_empty(uint32_t step_id) const noexcept {
        if (step_id == kNoProofStep || step_id > steps_.size()) return false;
        const auto& st = steps_[step_id - 1];
        return st.has_custom_text ? (st.tptp_clause_text == "$false") : st.lits.empty();
    }

    size_t checkpoint() const noexcept { return steps_.size(); }
    void truncate(size_t n) noexcept {
        if (n < steps_.size()) steps_.resize(n);
        if (refutation_id_ > steps_.size()) refutation_id_ = kNoProofStep;
    }

    // Extract ONLY steps reachable backward from `refutation_id_`, format their TPTP clause
    // strings while `arena` is still alive, and return a self-contained `FoProofTrace`.
    FoProofTrace finalize_reachable(const FoTermArena& arena,
                                    const FoTheoryContext* tctx) const;

    // TPTP CNF formatting helpers.
    static std::string format_tptp_term(const FoTermArena& arena,
                                        const FoTheoryContext* tctx,
                                        FoTermId t);
    static std::string format_tptp_lit(const FoTermArena& arena,
                                       const FoTheoryContext* tctx,
                                       const FoLit& lit);
    static std::string format_tptp_clause(const FoTermArena& arena,
                                          const FoTheoryContext* tctx,
                                          const std::vector<FoLit>& lits);

private:
    std::vector<FoProofStep> steps_;
    uint32_t refutation_id_ = kNoProofStep;
};

} // namespace helix::fo
