#pragma once

#include "logic/formula_features.hpp"
#include "logic/rational.hpp"
#include "logic/term.hpp"
#include "logic/theory.hpp"
#include "opt/maxsmt.hpp"
#include "opt/opt_value.hpp"
#include "opt/optsmt.hpp"
#include "smtlib2/helix_solver.hpp"

#include <cstdint>
#include <functional>
#include <ostream>
#include <string>
#include <unordered_map>
#include <vector>

namespace helix::opt {

struct OptStats {
    uint64_t check_calls = 0;
    uint64_t solver_checks = 0;
    uint64_t worker_builds = 0;
    uint64_t worker_reuses = 0;
    double last_time_sec = 0.0;
};

struct OptParams {
    std::string priority = "lex";         // "lex" | "box" | "pareto"
    std::string maxsat_engine = "maxres"; // "maxres" | "rc2" | "linear" | "maxresw" | "pd-maxres" | "maxres-bin" | "rc2bin"
    std::string optsmt_engine = "basic";  // "basic" | "symba"
    uint32_t bisect_rounds = 64;
    std::string bv_box_engine = "basic";  // "basic" | "bit_level"
    uint32_t bv_box_threads = 1;          // Used by bv_box_engine="bit_level": 0 = auto, 1 = single-threaded, >=2 = parallel
    uint32_t bv_box_chunk_bits = 1;       // Bit-decision steps per checkout in bv_box_engine="bit_level" (1 = bit-level, >=w = objective-level)
    bool elim_quantifiers = true;
    bool maxlex_enable = true;
    bool enable_core_rotate = true;
    bool maxres_lp_relaxation = true;
    uint64_t lp_relaxation_rlimit = 1000000;
    bool elim_01 = true;
    bool pareto_cone_step = true;
    bool enable_sat = true;
    bool enable_lns = false;
    uint32_t lns_conflicts = 1000;
    bool enable_sls = false;
    bool lex_after_unbounded = true;
    bool dump_models = false;
    bool dump_benchmarks = false;
    std::string solution_prefix;
    bool incremental = false;
    bool validate = false;
    int64_t timeout_ms = 0;
    int64_t rlimit = 0;
    int64_t random_seed = 0;
    std::string logic;

    // Worker solver forwarding options.
    std::string sat_solver = "auto";
    std::string sat_profile = "default";
    std::string mcsat_mode = "auto";
    bool mcsat_na_mgcd = false;
    bool mcsat_na_nlsat = false;
    bool mcsat_na_bound = false;
    int64_t mcsat_na_bound_min = -1;
    int64_t mcsat_na_bound_max = -1;
    bool mcsat_l2o = false;
    bool mcsat_partial_restart = true;
    bool core_minimize = false;
};

// Optimization Modulo Theories context (inspired by Z3's opt::context).
// Manages hard constraints, tracked assertions (unsat cores), weighted soft constraints
// grouped by id, maximize/minimize objectives, incremental push/pop, and lex/box/pareto
// multi-objective prioritization.
//
// All Term* and FunctionSymbol* owned/accepted by OptContext live in `th_`.
class OptContext {
public:
    enum class ObjKind : uint8_t {
        Maximize,
        Minimize,
        MaxSmt,
    };

    struct Objective {
        ObjKind kind = ObjKind::Maximize;
        Term* term = nullptr;                    // Maximize / Minimize
        std::string soft_id;                     // MaxSmt group identifier
        std::vector<SoftConstraint> softs;       // MaxSmt terms & weights
        OptValue lower = OptValue::neg_inf();
        OptValue upper = OptValue::pos_inf();
    };

    explicit OptContext(Theory& th);
    ~OptContext();

    Theory& theory() noexcept { return th_; }
    const Theory& theory() const noexcept { return th_; }

    OptParams& params() noexcept { return params_; }
    const OptParams& params() const noexcept { return params_; }
    void clear_iterators();

    void push();
    void pop(uint32_t levels = 1);
    uint32_t num_scopes() const noexcept { return static_cast<uint32_t>(hard_marks_.size()); }

    void add_hard(Term* f);
    void add_hard_tracked(Term* f, Term* track_lit);
    unsigned add_soft(Term* f, const Rational& weight, std::string_view id = "");
    unsigned add_objective(Term* obj, bool is_max);
    void set_initial_value(Term* var, Term* val);

    // Register a callback invoked whenever an improving model is found during optimize().
    // Inside the callback, add_hard() may be called to dynamically strengthen constraints.
    void set_on_model(OptOnModelCallback cb);
    bool has_on_model() const noexcept { return static_cast<bool>(on_model_cb_); }

    LBool optimize(const std::vector<Term*>& assumptions = {});

    unsigned num_objectives() const noexcept { return static_cast<unsigned>(objectives_.size()); }
    const Objective& objective(unsigned idx) const;
    Term* get_objective_term(unsigned idx) const;
    OptValue get_lower_value(unsigned idx) const;
    OptValue get_upper_value(unsigned idx) const;
    Term* get_lower_term(unsigned idx) const;
    Term* get_upper_term(unsigned idx) const;
    std::vector<Term*> get_lower_vector(unsigned idx) const;
    std::vector<Term*> get_upper_vector(unsigned idx) const;

    const std::vector<Term*>& get_hard_constraints() const noexcept { return hard_; }
    const std::vector<std::pair<Term*, Term*>>& get_tracked_assertions() const noexcept { return tracked_; }
    const std::vector<std::pair<Term*, Term*>>& get_initial_values() const noexcept { return init_vals_; }
    const std::vector<Term*>& get_unsat_core() const noexcept { return unsat_core_; }
    const OptModelSnapshot& get_model() const noexcept { return model_; }
    const OptModelSnapshot& get_box_model(unsigned idx) const;
    size_t num_box_models() const noexcept { return box_models_.size(); }
    const std::string& reason_unknown() const noexcept { return reason_unknown_; }
    const OptStats& stats() const noexcept { return stats_; }
    LBool last_result() const noexcept { return last_result_; }

    void display_assignment(std::ostream& out) const;
    std::string to_string() const;

    // Evaluates a ground term against the last captured optimal model snapshot.
    Term* evaluate_in_model(Term* t) const;

    // Copies only optimization results (bounds, model, core, stats, status) without
    // modifying push/pop scope trails or declared constraints/objectives.
    void apply_results_from(const OptContext& src);

    // Clones constraints, objectives, parameters, and state into `dst_th`.
    void clone_state_from(const OptContext& src,
                          const std::function<Term*(Term*)>& tr_term,
                          const std::function<FunctionSymbol*(FunctionSymbol*)>& tr_fun,
                          const std::function<Sort*(Sort*)>& tr_sort);

private:
    struct WorkerState;
    struct HardFeatureCache {
        size_t scanned_hard = 0;
        size_t scanned_tracked = 0;
        FormulaFeatures features{};
        bool has_quant = false;
        bool all_linear = true;
    };

    void refresh_hard_feature_cache() const;
    WorkerState& ensure_worker(bool pure_linear_mode, bool has_maxsmt,
                               const std::vector<Term*>& assumptions);
    void unwind_worker_pareto();
    void reset_worker();
    OptModelSnapshot translate_model_from(HelixSolver& worker,
                                          const std::vector<std::pair<FunctionSymbol*, Term*>>& wconsts,
                                          const std::string& wmodel_str,
                                          const std::vector<ModelBuilder::FuncInterpData>& wfis,
                                          const std::vector<std::pair<Sort*, std::vector<Term*>>>& wunivs,
                                          const std::vector<ModelBuilder::DivZeroEntry>& wdz,
                                          const std::vector<ModelBuilder::FpPartialEntry>& wfp,
                                          const std::vector<FunctionSymbol*>& wunmat_strings);
    OptModelSnapshot translate_model_snapshot(HelixSolver& worker, const OptModelSnapshot& wsnap);
    void copy_model_from(HelixSolver& worker,
                         const std::vector<std::pair<FunctionSymbol*, Term*>>& wconsts,
                         const std::string& wmodel_str,
                         const std::vector<ModelBuilder::FuncInterpData>& wfis,
                         const std::vector<std::pair<Sort*, std::vector<Term*>>>& wunivs,
                         const std::vector<ModelBuilder::DivZeroEntry>& wdz,
                         const std::vector<ModelBuilder::FpPartialEntry>& wfp,
                         const std::vector<FunctionSymbol*>& wunmat_strings);
    void emit_model_hooks(const OptModelSnapshot& snap);
    void reset_pareto();
    void reset_box();
    void reset_objective_bounds();
    MaxSmtConfig make_maxsmt_cfg(WorkerState& ws, bool enable_hooks);
    OptSmtConfig make_optsmt_cfg(WorkerState& ws, bool enable_hooks);
    void build_eff_hard_assumps(const std::vector<Term*>& assumptions,
                                std::vector<Term*>& eff_hard,
                                std::vector<Term*>& eff_assumps) const;
    bool try_solve_direct_sat_fast_path(const std::vector<Term*>& assumptions,
                                        bool need_assumps,
                                        LBool& out_res);
    bool try_solve_bv_box_bit_level(WorkerState* ws,
                                    const std::vector<Term*>& assumptions,
                                    int64_t timeout_ms,
                                    std::vector<bool>* pre_solved,
                                    LBool& overall);
    LBool solve_lex_maxsmt_after_unbounded(WorkerState& ws,
                                           size_t obj_idx,
                                           const std::vector<SoftConstraint>& wsofts,
                                           const std::vector<std::pair<Term*, bool>>& w_unb_objs,
                                           bool is_last,
                                           bool& have_any_model);
    LBool optimize_impl(const std::vector<Term*>& assumptions);
    Term* evaluate_in_snapshot(const OptModelSnapshot& snap, Term* root) const;
    void validate_result(LBool status, const std::vector<Term*>& assumptions) const;
    LBool execute_lex(WorkerState& ws, const std::vector<Term*>& assumptions);
    LBool execute_box(WorkerState& ws, const std::vector<Term*>& assumptions);
    LBool execute_pareto(WorkerState& ws, const std::vector<Term*>& assumptions);
    void capture_worker_unsat_core(WorkerState& ws,
                                   const std::vector<Term*>& assumptions,
                                   bool had_assumps);

    Theory& th_;
    OptParams params_;
    OptStats stats_;
    LBool last_result_ = LBool::UNKNOWN;
    std::string reason_unknown_;

    std::vector<Term*> hard_;
    std::vector<uint8_t> hard_is_tracked_; // 1 if hard_[i] came from add_hard_tracked
    std::vector<std::pair<Term*, Term*>> tracked_; // (formula, track_lit)
    std::vector<std::pair<Term*, Term*>> init_vals_;
    std::vector<Objective> objectives_;
    std::unordered_map<std::string, unsigned> soft_id_to_idx_;
    std::vector<size_t> soft_term_trail_; // objective indices where a soft was appended

    // Push/pop marks
    std::vector<size_t> hard_marks_;
    std::vector<size_t> tracked_marks_;
    std::vector<size_t> init_marks_;
    std::vector<size_t> obj_marks_;
    std::vector<size_t> soft_trail_marks_;

    // Last check results
    OptModelSnapshot model_;
    std::vector<Term*> unsat_core_;

    // Per-objective box model storage (get_box_model + cross-check iteration).
    bool box_active_ = false;
    size_t box_index_ = 0;
    std::vector<OptModelSnapshot> box_models_;
    std::vector<LBool> box_statuses_;
    std::vector<Term*> box_assumps_;

    // Pareto GIA state (blocked dominated region across successive check() calls)
    bool pareto_active_ = false;
    bool pareto1_done_ = false;
    std::vector<std::vector<OptValue>> pareto_points_;
    std::vector<Term*> pareto_assumps_;
    uint64_t pareto_epoch_ = 0;

    // Incremental scoped feature cache over `hard_` and `tracked_`.
    mutable HardFeatureCache hard_cache_;
    std::vector<HardFeatureCache> hard_cache_marks_;

    // Model callback & dumping state
    OptOnModelCallback on_model_cb_;
    bool calling_on_model_ = false;
    std::vector<Term*> callback_extra_hard_;
    uint64_t model_dump_counter_ = 0;
    uint64_t bench_dump_counter_ = 0;

    // Reusable incremental worker solver (lazily created, scope-synced with push/pop).
    std::unique_ptr<WorkerState> worker_;
};

} // namespace helix::opt
