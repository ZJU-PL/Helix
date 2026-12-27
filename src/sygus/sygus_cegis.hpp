#pragma once

#include "logic/script.hpp"
#include "logic/term.hpp"
#include "logic/theory.hpp"
#include "option/option_map.hpp"
#include "sygus/sygus_enumerator.hpp"
#include "sygus/sygus_eval.hpp"
#include "sygus/sygus_rewriter.hpp"
#include "sygus/sygus_verifier.hpp"
#include "util/timeout.hpp"

#include <cstdint>
#include <span>
#include <string>
#include <vector>

namespace helix::sygus {

struct CegisOptions {
    RewriteLevel rewrite_level = RewriteLevel::EXTENDED;
    bool repair_const = true;
    bool minimize_grammar = true;
    bool check_synth_sol = false;
    uint32_t max_size = 0;            // 0 = unlimited
    uint64_t max_candidates = 0;      // 0 = unlimited
    int64_t verify_timeout_ms = 0;    // 0 = inherit parent timeout
    int64_t repair_timeout_ms = 1000; // per-skeleton constant repair budget
    std::string sat_solver = "auto";
};

struct CegisStats {
    uint64_t candidates_enumerated = 0;
    uint64_t prefilter_rejected = 0;
    uint64_t verify_calls = 0;
    uint64_t repair_calls = 0;
    uint64_t repair_successes = 0;
    uint64_t cex_count = 0;
    uint64_t ite_tree_attempts = 0;
};

// Solves `AnyConstant` hole variables (`c_0, c_1, ...`) in candidate skeletons.
// Uses a two-stage strategy:
//   1. Fast quantifier-free finite-point CEGIS fitting over accumulated counterexamples
//      (handles linear, bilinear `c_0 * x + c_1`, BV, String, Real, and DT skeletons).
//   2. Exact quantified Exists-Forall (`forall x. F(skel[c, x], x)`) solve via HelixSolver's
//      EfSolver / QsatSolver / CEGQI for threshold/inequality constants.
class SygusRepairConst {
public:
    struct RepairResult {
        enum class Status : uint8_t {
            REPAIRED = 0,
            INFEASIBLE = 1,
            UNKNOWN = 2,
        };
        Status status = Status::INFEASIBLE;
        std::vector<Term*> concrete_bodies;
        std::vector<VerifyResult> new_cexes;
    };

    SygusRepairConst(Theory& th,
                     const SynthConjecture& conj,
                     SynthVerifier& verifier,
                     const TimeoutHandler* parent_timeout = nullptr,
                     std::string sat_solver = "auto");

    RepairResult repair(std::span<Term* const> skeleton_bodies,
                        const std::vector<std::vector<TermVariable*>>& holes_per_fun,
                        const std::vector<SamplePoint>& cex_points,
                        const std::vector<std::vector<Term*>>& blocked_solutions = {},
                        int64_t timeout_ms = 1000);

private:
    bool is_distinct_from_blocked(std::span<Term* const> concrete_bodies,
                                  const std::vector<std::vector<Term*>>& blocked_solutions) const;
    bool supports_quantified_ef_repair(std::span<Term* const> skeleton_bodies,
                                       std::span<TermVariable* const> holes) const;

    Theory& th_;
    const SynthConjecture& conj_;
    SynthVerifier& verifier_;
    const TimeoutHandler* parent_timeout_ = nullptr;
    std::string sat_solver_;
};

// Counterexample-Guided Inductive Synthesis (CEGIS) engine supporting single- and
// multi-function synthesis, arena-free concrete counterexample pre-filtering,
// observational-equivalence pruning (ExampleEvalCache), greedy ITE decision-tree
// acceleration, AnyConstant repair, solution blocking (`check-synth-next`),
// exact finite-grammar exhaustion (`NO_SOLUTION`), and `--check-synth-sol`.
class CegisEngine {
public:
    CegisEngine(Theory& th,
                SynthConjecture conj,
                CegisOptions opts = {},
                const TimeoutHandler* timeout = nullptr);

    // Runs CEGIS synthesis, avoiding any solution semantically equivalent to an entry
    // in `blocked_solutions` (each entry aligned with `conj.synth_funs`).
    SynthResult solve(const std::vector<std::vector<Term*>>& blocked_solutions = {});

    const CegisStats& stats() const noexcept { return stats_; }
    const std::vector<SamplePoint>& counterexamples() const noexcept { return cex_points_; }

private:
    bool is_timed_out() const noexcept;
    bool passes_counterexamples(std::span<Term* const> cand_bodies,
                                std::span<const SamplePoint> points);
    bool eval_conjecture_at_point(std::span<Term* const> cand_bodies,
                                  const SamplePoint& pt);
    bool is_distinct_from_blocked(std::span<Term* const> cand_bodies,
                                  const std::vector<std::vector<Term*>>& blocked_solutions,
                                  SynthVerifier& verifier);

    SynthResult solve_single(SynthVerifier& verifier,
                             const std::vector<std::vector<Term*>>& blocked_solutions);
    SynthResult solve_multi(SynthVerifier& verifier,
                            const std::vector<std::vector<Term*>>& blocked_solutions);

    // Greedy ITE decision-tree synthesis over cached grammar terms when `grammar.has_ite()`.
    Term* try_build_ite_tree(const SygusGrammar& grammar,
                             const SygusEnumerator& enumerator,
                             NtId cond_nt,
                             const std::vector<SamplePoint>& f_inputs_per_cex);

    SynthResult finalize_solution(std::span<Term* const> bodies,
                                  SynthVerifier& verifier);

    Theory& th_;
    SynthConjecture conj_;
    CegisOptions opts_;
    const TimeoutHandler* timeout_ = nullptr;
    SygusRewriter rewriter_;
    SygusEvaluator evaluator_;
    CegisStats stats_;
    std::vector<SamplePoint> cex_points_;
};

} // namespace helix::sygus
