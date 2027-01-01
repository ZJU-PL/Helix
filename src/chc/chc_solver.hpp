#pragma once

#include "chc/chc_clause.hpp"
#include "option/option_map.hpp"
#include "util/timeout.hpp"

#include <cstdint>
#include <functional>
#include <memory>
#include <span>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace helix::chc {

struct ChcParams {
    std::string engine = "auto";      // "auto" | "portfolio" | "cegar" | "spacer" | "symex" | "kind" | "tpa" | "bit-ic3" | "quic3" | "ice" | "symabs"
    bool preprocess = true;
    bool template_interp = true;
    bool accel = true;
    std::string bv_encoding = "auto"; // "auto" | "int" | "native"
    bool verify_solution = true;
    bool produce_proofs = false;
    uint32_t max_iterations = 0;      // 0 = unlimited
    uint32_t symex_max_depth = 0;     // 0 = unlimited in single-engine symex (portfolio probe defaults to 16)
    int64_t symex_timeout_ms = 500;
    bool array_split = true;
    bool adt_expand = true;
    bool use_global_guidance = true;
    bool enable_bit_ic3 = true;
    bool enable_quic3 = true;
    bool enable_tpa = true;
    bool enable_kind = true;
    bool enable_ice = true;
    bool enable_ice_sfa = true;
    bool enable_ice_sfa_joint = true;
    bool enable_str_exact_teacher = true;
    uint32_t ice_sfa_max_states_per_rel = 6;
    uint32_t ice_sfa_max_total_states = 12;
    uint32_t ice_sfa_max_minterms = 16;
    bool enable_symabs = false;       // Opt-in in portfolio (default false)
    std::string symabs_domain = "auto";
    bool symabs_lbe = true;
    uint32_t symabs_widening_delay = 2;
    uint32_t symabs_narrowing_iters = 4;
    uint32_t symabs_max_oct_cluster = 8;
    uint32_t symabs_partition_bits = 3;
    bool share_hints = true;
    uint32_t portfolio_max_rounds = 6; // 0 = single round only
    int64_t timeout_ms = 0;
    int64_t resource_limit = 0;
    std::string sat_solver = "auto";
    LogProxy* logger = nullptr;

    static ChcParams from_option_map(const OptionMap& opts);
};

struct ChcStageTrace {
    std::string engine;
    uint32_t round = 0;
    int64_t slice_ms = 0;          // Proportional wall-clock safety cap (0 when unbounded)
    uint64_t slice_rlimit = 0;     // Deterministic resource budget for this slice (0 = unlimited)
    uint64_t resource_used = 0;    // Actual deterministic resource ticks consumed
    double elapsed_ms = 0.0;
    std::string outcome; // "sat" | "unsat" | "unknown" | "rlimit" | "timeout" | "inapplicable"
};

struct ChcRoundBudget {
    uint32_t round = 1;
    int64_t base_slice_ms = 0;            // 0 when no global timeout; proportional safety cap otherwise
    int64_t symex_slice_ms = 0;
    uint64_t base_slice_rlimit = 300000;  // Deterministic per-engine SMT resource budget
    uint64_t symex_slice_rlimit = 100000;
    uint32_t spacer_max_level = 64;
    uint32_t spacer_max_pobs = 3000;
    uint32_t kind_max_k = 32;
    uint32_t tpa_max_level = 18;
    uint32_t tpa_max_refinements = 320;
    uint32_t cegar_max_iterations = 0;
    uint32_t bit_ic3_max_level = 128;
    uint32_t bit_ic3_max_pobs = 15000;
    uint32_t quic3_max_level = 40;
    uint32_t quic3_max_pobs = 2500;
    uint32_t ice_max_iterations = 80;
    uint32_t ice_max_samples = 2048;
    uint32_t symex_max_depth = 16;
    uint32_t symex_max_states = 512;
};

// Compute geometric escalation parameters, deterministic rlimit budget, and optional
// proportional wall-clock safety cap for Round `round >= 2`.
// `remaining_ms` < 0 means no global timeout (`base_slice_ms == 0`, pure deterministic slicing).
ChcRoundBudget compute_escalation_round_budget(uint32_t round,
                                               uint32_t max_rounds,
                                               int64_t remaining_ms,
                                               uint32_t engines_left);

struct ChcStats {
    uint64_t solve_calls = 0;
    uint64_t cegar_refinements = 0;
    uint64_t cegar_preds = 0;
    uint64_t symex_states = 0;
    uint64_t spacer_lemmas = 0;
    uint64_t spacer_max_level = 0;
    uint64_t accel_clauses = 0;
    uint64_t kind_k_reached = 0;
    uint64_t tpa_refinements = 0;
    uint64_t bit_ic3_lemmas = 0;
    uint64_t quic3_quant_lemmas = 0;
    uint64_t ice_iterations = 0;
    uint64_t ice_samples = 0;
    uint64_t symabs_iterations = 0;
    uint64_t symabs_alpha_calls = 0;
    uint64_t symabs_invariants_exported = 0;
    uint64_t portfolio_rounds = 0;
    uint64_t portfolio_stages = 0;
    double last_time_sec = 0.0;
    std::string winning_engine;
    std::vector<ChcStageTrace> stage_trace;
};

struct ChcSolveResult {
    LBool status = LBool::UNKNOWN; // SAT = invariants exist (safe), UNSAT = counterexample exists
    ChcSolution solution;
    ChcCounterexample cex;
    std::vector<std::vector<std::vector<Term*>>> spacer_frames;
    std::string reason_unknown;
    ChcStats stats;
};

// Unified CHC solver orchestrating preprocessing, forward symex/BMC, bottom-up CEGAR
// (with tree & template interpolation), word-level BV encoding, and Spacer-PDR portfolio,
// plus incremental CHC context management for Fixedpoint API and push/pop SMT-LIB2 HORN scripts.
class ChcSolver {
public:
    explicit ChcSolver(Theory& th);

    Theory& theory() noexcept { return th_; }
    const Theory& theory() const noexcept { return th_; }

    ChcParams& params() noexcept { return params_; }
    const ChcParams& params() const noexcept { return params_; }
    const ChcStats& stats() const noexcept { return stats_; }
    const ChcStats& last_stats() const noexcept { return last_stats_; }

    // -----------------------------------------------------------------
    // One-shot solving (used by HelixSolver in `(set-logic HORN)` mode)
    // -----------------------------------------------------------------
    ChcSolveResult solve_problem(const ChcProblem& prob,
                                 const TimeoutHandler* timeout = nullptr);

    ChcSolveResult solve_assertions(std::span<Term* const> assertions,
                                    const TimeoutHandler* timeout = nullptr);

    // Format model string from the last SAT `solve_assertions` / `solve_problem` call.
    std::string format_last_model() const;
    // Build/format CHC hyper-resolution refutation proof from the last UNSAT call.
    Term* get_last_proof() const;
    std::string format_last_proof(bool use_cse = true) const;
    bool has_last_proof() const noexcept;
    const ChcProblem* last_problem() const noexcept { return last_problem_.get(); }
    const ChcSolution& last_solution() const noexcept { return last_solution_; }
    const ChcCounterexample& last_cex() const noexcept { return last_cex_; }
    LBool last_status() const noexcept { return last_status_; }
    const std::string& last_reason_unknown() const noexcept { return last_reason_unknown_; }

    // -----------------------------------------------------------------
    // Incremental Fixedpoint / CHC Context API (push/pop, rules, queries)
    // -----------------------------------------------------------------
    void push();
    void pop(uint32_t levels = 1);
    void reset();

    void register_relation(FunctionSymbol* fn);
    void add_rule(Term* rule, std::string_view name = "");
    void update_rule(Term* rule, std::string_view name);
    void add_fact(FunctionSymbol* rel, std::span<Term* const> args);
    void assert_axiom(Term* axiom);

    // Z3 Fixedpoint query semantics:
    //   Returns LBool::SAT   if `query` IS derivable (counterexample exists!)
    //   Returns LBool::UNSAT if `query` is NOT derivable (safe; inductive invariants exist!)
    //   Returns LBool::UNKNOWN otherwise.
    LBool query(Term* query_expr, const TimeoutHandler* timeout = nullptr);
    LBool query_relations(std::span<FunctionSymbol* const> rels,
                          const TimeoutHandler* timeout = nullptr);

    // After Fixedpoint `query`:
    //   - If query returned UNSAT (safe): returns ground safety answer / invariant summary
    //   - If query returned SAT (derivable): returns counterexample witness term
    Term* get_answer() const;

    // Cover / frame inspection (Z3 Fixedpoint parity):
    //   level < 0 => inductive invariant (infinity level) for `pred`.
    //   level >= 0 => frame `level` lemmas for `pred` (when available).
    uint32_t get_num_levels(FunctionSymbol* pred) const;
    Term* get_cover_delta(int level, FunctionSymbol* pred) const;
    void add_cover(int level, FunctionSymbol* pred, Term* property,
                   std::vector<TermVariable*> formal_vars = {});

    std::vector<Term*> get_rules() const;
    std::vector<Term*> get_assertions() const;
    std::string to_string(std::span<Term* const> queries = {}) const;

private:
    struct CoreNonBvOptions {
        bool prefer_cegar = false;
        // 0 = normal (use params_.portfolio_max_rounds);
        // 1 = Round 1 only;
        // >= 2 = execute a single escalated round at this exact round scale (used inside BV-Int).
        uint32_t fixed_round_scale = 0;
        std::function<bool(uint32_t round, const ChcRoundBudget& rb)> extra_round_hook;
        std::unordered_map<uint32_t, std::vector<Term*>>* shared_cegar_inout = nullptr;
        std::unordered_map<uint32_t, std::vector<Term*>>* shared_spacer_inout = nullptr;
        std::vector<ChcStageTrace>* trace_sink = nullptr;
    };

    ChcSolveResult solve_core_non_bv(
        const ChcProblem& prob,
        const std::unordered_map<uint32_t, std::vector<Term*>>& seed_preds,
        const std::unordered_map<uint32_t, std::vector<Term*>>& spacer_covers,
        const TimeoutHandler* timeout,
        const CoreNonBvOptions& opts);

    Theory& th_;
    ChcParams params_;
    ChcStats stats_;
    ChcStats last_stats_;

    // Last one-shot or query result state
    std::unique_ptr<ChcProblem> last_problem_;
    LBool last_status_ = LBool::UNKNOWN; // CHC polarity (SAT=safe, UNSAT=cex)
    ChcSolution last_solution_;
    ChcCounterexample last_cex_;
    std::vector<std::vector<std::vector<Term*>>> last_frames_;
    std::string last_reason_unknown_;
    bool last_was_fp_query_ = false;
    LBool last_fp_result_ = LBool::UNKNOWN; // Fixedpoint polarity (SAT=derivable, UNSAT=safe)

    // Incremental Fixedpoint state (scoped with push/pop)
    struct RuleEntry {
        Term* term = nullptr;
        std::string name;
    };
    struct CoverEntry {
        FunctionSymbol* pred = nullptr;
        int level = -1;
        Term* property = nullptr;
        std::vector<TermVariable*> formal_vars;
    };
    std::vector<FunctionSymbol*> reg_rels_order_;
    std::unordered_set<FunctionSymbol*> reg_rels_;
    std::vector<RuleEntry> fp_rules_;
    std::vector<Term*> fp_axioms_;
    std::vector<CoverEntry> fp_covers_;

    struct ScopeMark {
        size_t rels_size = 0;
        size_t rules_size = 0;
        size_t axioms_size = 0;
        size_t covers_size = 0;
    };
    std::vector<ScopeMark> scope_marks_;
};

} // namespace helix::chc
