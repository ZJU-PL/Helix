#pragma once

#include "chc/analysis/chc_karr.hpp"
#include "chc/chc_clause.hpp"
#include "chc/analysis/chc_pred_store.hpp"
#include "chc/analysis/chc_tree_interp.hpp"
#include "chc/chc_verifier.hpp"
#include "model/mbp/mbp.hpp"
#include "util/timeout.hpp"

#include <algorithm>
#include <chrono>
#include <cstdint>
#include <memory>
#include <optional>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace helix::chc::ts_detail {

// =========================================================================
// Shared Utilities & Formula Normalizers
// =========================================================================

class ScopedSliceTimeout final : public TimeoutHandler {
public:
    ScopedSliceTimeout(const TimeoutHandler* parent, int64_t slice_ms) : parent_(parent) {
        int64_t eff_ms = slice_ms;
        if (parent_ && parent_->has_timeout()) {
            int64_t rem = parent_->remaining_ms();
            eff_ms = (eff_ms > 0) ? std::min(eff_ms, rem) : rem;
        }
        if (eff_ms > 0) set_timeout_ms(eff_ms);
    }

    bool is_cancelled() const noexcept override {
        return TimeoutHandler::is_cancelled() || (parent_ && parent_->is_cancelled());
    }

    bool is_termination_requested() const override {
        return TimeoutHandler::is_termination_requested() ||
               (parent_ && parent_->is_termination_requested());
    }

private:
    const TimeoutHandler* parent_ = nullptr;
};

bool is_timed_out(const TimeoutHandler* timeout);
int64_t compute_slice_ms(const TimeoutHandler* timeout, int64_t cap_ms,
                         int64_t min_ms = 50, int div_rem = 3);
bool is_pure_over_vars(const Term* t, const std::unordered_set<TermVariable*>& allowed);
bool extract_const_rational(const Term* t, Rational& out);
size_t bounded_tree_size(const Term* root, size_t cap);

Term* rename_state_vars(Theory& th, Term* formula,
                        const std::vector<TermVariable*>& from_vars,
                        const std::vector<TermVariable*>& to_vars,
                        const std::vector<TermVariable*>& local_vars = {},
                        std::string_view local_prefix = "loc");

Term* rename_state_and_primed(Theory& th, Term* formula,
                              const std::vector<TermVariable*>& x_from,
                              const std::vector<TermVariable*>& x_to,
                              const std::vector<TermVariable*>& xp_from,
                              const std::vector<TermVariable*>& xp_to,
                              const std::vector<TermVariable*>& local_vars = {},
                              std::string_view local_prefix = "tloc");

Term* mk_state_eq(Theory& th,
                  const std::vector<TermVariable*>& a,
                  const std::vector<TermVariable*>& b);

// =========================================================================
// Clean Craig Interpolation & Simplification
// =========================================================================

Term* simplify_disj_subsumption(Theory& th,
                                std::vector<Term*> disjs,
                                const TimeoutHandler* timeout,
                                const std::string& sat_solver);

enum class ItpStrength : uint8_t {
    Strong = 0, // A-biased (McMillan + optional compact DNF/shadowing)
    Weak = 1,   // B-biased via dual polarity (B, A) + negation (compact when B is small!)
    Direct = 2, // Fast direct ProofInterp(A, B), then dual polarity
};

Term* compress_via_atom_cover(Theory& th,
                              Term* form_a,
                              Term* form_b,
                              Term* cand,
                              const std::unordered_set<TermVariable*>& allowed,
                              const TimeoutHandler* timeout,
                              const std::string& sat_solver,
                              uint32_t max_cubes = 32,
                              int64_t slice_ms = 140);

Term* compute_clean_interpolant(Theory& th,
                                Term* formula_a,
                                Term* formula_b,
                                const std::vector<TermVariable*>& iface,
                                ItpStrength strength,
                                const TimeoutHandler* timeout,
                                const std::string& sat_solver,
                                int64_t total_slice_ms = 320,
                                bool require_small_tree = false);

// =========================================================================
// Compact Multi-Location LinearTS (Acyclic Helpers + Linear Chain Inlining)
// =========================================================================

struct CexOrigin;

struct HelperBranchOrigin {
    uint32_t orig_clause_id = 0;
    // Aligned with `prob.clauses[orig_clause_id].body`:
    //   non-null => derivation subtree for an inlined helper body atom
    //   nullptr  => the single linear predecessor relation (attached sequentially!)
    std::vector<std::shared_ptr<const CexOrigin>> slot_children;
};

// Exact derivation origin for an original clause or multi-clause acyclic helper.
// Fast path: `branches.size() == 1`. Multi-clause acyclic helpers have `branches.size() > 1`
// and are resolved to concrete single-clause derivations at CEX construction time.
struct CexOrigin {
    std::vector<HelperBranchOrigin> branches;

    static CexOrigin single(uint32_t cid,
                            std::vector<std::shared_ptr<const CexOrigin>> children = {}) {
        CexOrigin o;
        o.branches.push_back(HelperBranchOrigin{cid, std::move(children)});
        return o;
    }
};

struct VirtualClause {
    std::optional<RelApp> body;  // nullopt => fact
    std::optional<RelApp> head;  // nullopt => query
    Term* constraint = nullptr;  // Bool formula over clause-local fresh vars
    std::vector<CexOrigin> origins; // Ordered chain of original clause derivations
};

struct InlinedHelperRec {
    uint32_t rel_id = 0;
    std::vector<uint32_t> def_clause_ids;
    Term* formula = nullptr;                  // Over rel.canonical_params + locals
    std::vector<TermVariable*> local_vars;
    bool is_qf_exact = false;
    std::shared_ptr<const CexOrigin> origin;
};

struct LinearInlineRec {
    uint32_t rel_id = 0;
    std::vector<VirtualClause> in_clauses;  // Facts or transitions into rel_id
    std::vector<VirtualClause> out_clauses; // Transitions or queries out of rel_id
};

struct FactEntry {
    std::vector<CexOrigin> origins;
    Term* formula = nullptr; // Over x + local_vars
    std::vector<TermVariable*> local_vars;
};

struct TransEntry {
    std::vector<CexOrigin> origins;
    Term* formula = nullptr; // Over x + xp + local_vars
    std::vector<TermVariable*> local_vars;
};

struct BadEntry {
    std::vector<CexOrigin> origins;
    Term* formula = nullptr;    // Over x + local_vars
    std::vector<TermVariable*> local_vars;
    Term* qf_formula = nullptr; // Exact quantifier-free over x only (nullptr if uneliminable locals)
};

struct FunctionalBranch {
    Term* guard = nullptr;   // Over x only
    std::vector<Term*> next; // next[i] over x only, aligned with ts.x
};

enum class LocEncoding : uint8_t {
    None = 0,     // 1 active relation
    IntLoc = 1,   // 1 Int variable `loc` in [0, m-1]
    RealLoc = 2,  // 1 Real variable `loc` in {0.0, ..., (m-1).0}
    BoolBits = 3, // ceil(log2(m)) Bool variables (pure Bool or BV)
};

struct LinearTS {
    static constexpr size_t kMaxActiveRels = 512;

    const ChcProblem* prob = nullptr;
    Theory* th = nullptr;
    bool pure_bv = false;
    bool allow_bv = false;

    // Trivial outcomes detected during construction
    bool trivial_sat = false;
    bool trivial_unsat = false;
    ChcSolution trivial_solution;
    ChcCounterexample trivial_cex;
    std::string reject_reason;

    // Relation classification & reconstruction stacks
    std::vector<InlinedHelperRec> inlined_helpers; // Forward topological order (leaves first)
    std::unordered_map<uint32_t, size_t> rel_to_helper_idx;
    std::vector<LinearInlineRec> linear_inline_stack; // LIFO reconstruction order
    std::unordered_set<uint32_t> linear_inlined_rels;

    std::vector<uint32_t> active_rels;
    std::unordered_map<uint32_t, uint32_t> rel_to_active_idx;
    std::unordered_set<uint32_t> fwd_reachable_rels;
    std::unordered_set<uint32_t> bwd_reachable_rels;
    std::unordered_set<uint32_t> peeled_sink_rels;

    LocEncoding loc_enc = LocEncoding::None;
    uint32_t loc_var_count = 0; // 0 (None), 1 (IntLoc/RealLoc), or loc_bits (BoolBits)

    // Canonical state variables (unprimed x, primed xp)
    std::vector<TermVariable*> x;
    std::vector<TermVariable*> xp;
    std::unordered_set<TermVariable*> x_set;
    std::unordered_set<TermVariable*> xp_set;

    // Per active relation: parameter index -> index in `x` (data slots start at `loc_var_count`)
    std::vector<std::vector<uint32_t>> active_param_slot;

    // Transition system components
    std::vector<FactEntry> facts;
    std::vector<TransEntry> trans;
    std::vector<BadEntry> bads;
    bool bad_qf_exact = true;

    bool use_loc() const noexcept { return loc_enc != LocEncoding::None; }

    WorkerMode worker_mode() const noexcept {
        return pure_bv ? WorkerMode::NativeBv : WorkerMode::Standard;
    }

    std::vector<TermVariable*> make_fresh_state(std::string_view prefix) const;
    Term* loc_eq_formula(uint32_t active_idx, const std::vector<TermVariable*>& st) const;
    Term* loc_domain_formula(const std::vector<TermVariable*>& st) const;
    Term* instantiate_init(const std::vector<TermVariable*>& st,
                           std::vector<Term*>* out_selectors = nullptr,
                           std::string_view prefix = "init") const;
    Term* instantiate_trans(const std::vector<TermVariable*>& st,
                            const std::vector<TermVariable*>& st_next,
                            std::vector<Term*>* out_selectors = nullptr,
                            std::string_view prefix = "tr") const;
    Term* instantiate_bad(const std::vector<TermVariable*>& st,
                          std::vector<Term*>* out_selectors = nullptr,
                          std::string_view prefix = "bad") const;
    Term* instantiate_bad_qf(const std::vector<TermVariable*>& st) const;
    Term* lift_rel_pred(uint32_t rel_id, Term* rel_pred) const;
    bool reconstruct_inlined_relations(ChcSolution& sol,
                                       const TimeoutHandler* timeout,
                                       const std::string& sat_solver) const;
    std::optional<ChcSolution> build_solution(Term* ts_inv,
                                              const TimeoutHandler* timeout = nullptr,
                                              const std::string& sat_solver = "auto") const;
    static bool origin_is_deterministic(const CexOrigin& orig);
    static bool emit_origin_step(ChcCounterexample& cex,
                                 const CexOrigin& orig,
                                 std::optional<uint32_t> linear_prev,
                                 uint32_t& out_node_id,
                                 size_t max_nodes = 4096);
    static std::optional<ChcCounterexample> resolve_origin_chain_cex(
        const ChcProblem& prob,
        WorkerMode mode,
        const std::vector<CexOrigin>& all_steps,
        const TimeoutHandler* timeout,
        const std::string& sat_solver,
        size_t max_nodes = 4096);
    std::optional<ChcCounterexample> build_cex(size_t fact_idx,
                                               const std::vector<size_t>& trans_indices,
                                               size_t bad_idx,
                                               const TimeoutHandler* timeout = nullptr,
                                               const std::string& sat_solver = "auto") const;
    bool extract_functional_branches(std::vector<FunctionalBranch>& out_branches,
                                     size_t max_branches = 32) const;
    static bool build(const ChcProblem& prob,
                      bool allow_bv,
                      bool inline_chains,
                      const TimeoutHandler* timeout,
                      const std::string& sat_solver,
                      LinearTS& out);
};

// =========================================================================
// Houdini 1-Inductive Auxiliary Invariant Discovery & Model/MBP Helpers
// =========================================================================

struct AuxInvResult {
    std::vector<Term*> invariants;
    Term* conjunction = nullptr;
};

AuxInvResult discover_aux_invariants(const LinearTS& ts,
                                     bool use_karr,
                                     bool use_interval,
                                     const TimeoutHandler* timeout,
                                     const std::string& sat_solver);

bool check_ts_1inductive(const LinearTS& ts,
                         Term* inv,
                         const TimeoutHandler* timeout,
                         const std::string& sat_solver);

bool check_ts_consecution(const LinearTS& ts,
                          Term* inv,
                          Term* extra_ctx_x,
                          Term* extra_ctx_xp,
                          const TimeoutHandler* timeout,
                          const std::string& sat_solver);

size_t pick_firing_index(Theory& th,
                         ChcWorkerSolver& worker,
                         const std::vector<Term*>& selectors,
                         size_t num_entries);

Term* project_implicant_mbp(Theory& th,
                            const mbp::EvalFn& eval_fn,
                            const std::vector<Term*>& formulas,
                            const std::vector<TermVariable*>& keep_vars,
                            const std::vector<TermVariable*>& canon_vars,
                            size_t max_out_dag = 512,
                            bool allow_bv = true);

Term* extract_mbp_state_cube(const LinearTS& ts,
                             ChcWorkerSolver& w,
                             const std::vector<TermVariable*>& keep_vars,
                             const std::vector<Term*>& formulas,
                             bool allow_mbp);

// =========================================================================
// Persistent Bounded IC3 / PD-KIND Strengthener (Shared by ChcKind & Split-TPA)
// =========================================================================

enum class PdrOutcome : uint8_t {
    Budget = 0,
    Safe = 1,
    Unsafe = 2,
};

struct PdrBurstResult {
    PdrOutcome outcome = PdrOutcome::Budget;
    Term* invariant = nullptr;
    std::vector<Term*> promoted_1ind;
    size_t cex_fact_idx = 0;
    std::vector<size_t> cex_trans_idxs;
    size_t cex_bad_idx = 0;
};

class BoundedPdrStrengthener {
public:
    BoundedPdrStrengthener(const LinearTS& ts,
                           Term* init_aux,
                           const TimeoutHandler* parent_timeout,
                           std::string sat_solver,
                           uint32_t max_frames = 16);

    void seed_global_invariant(Term* inv);

    void seed_frame_lemmas(uint32_t up_to, const std::vector<Term*>& lems);

    uint32_t total_blocked() const noexcept { return total_blocked_; }

    uint32_t cur_frontier() const noexcept { return frontier_; }

    PdrBurstResult run_burst(uint32_t target_depth,
                             int64_t slice_ms,
                             uint32_t max_blocks_in_burst = 40,
                             bool block_non_ind_frame = false);

private:
    void add_frame_lemma(uint32_t up_to, Term* lem);


    const LinearTS& ts_;
    Theory& th_;
    const TimeoutHandler* parent_timeout_ = nullptr;
    std::string sat_solver_;
    uint32_t max_frames_ = 16;

    Term* tr_formula_ = nullptr;
    std::vector<Term*> base_tr_sels_unused_;
    Term* bad_xp_ = nullptr;
    std::vector<Term*> bad_xp_sels_;
    bool use_mbp_ = true;

    std::unique_ptr<ChcWorkerSolver> init_w_;
    std::vector<Term*> init_sels_;
    std::unique_ptr<ChcWorkerSolver> ind1_w_;
    std::vector<Term*> step0_init_sels_;

    std::unordered_set<Term*, TermPtrHash, TermPtrEq> global_invs_;
    std::vector<Term*> global_inv_list_;
    std::vector<std::vector<Term*>> frames_;
    std::vector<std::unordered_set<Term*, TermPtrHash, TermPtrEq>> frame_sets_;
    std::vector<std::unique_ptr<ChcWorkerSolver>> step_solvers_;
    std::vector<std::vector<Term*>> step_tr_sels_;
    std::vector<Term*> step_tr_formulas_;

    uint32_t frontier_ = 1;
    uint32_t total_blocked_ = 0;
};

// Method 3: Bounded-Depth MBP / Mini-PDR k-Step Strengthening (works across BV, LRA, LIA, Bool,

} // namespace helix::chc::ts_detail
