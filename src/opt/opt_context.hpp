#pragma once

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

struct OptModelSnapshot {
    bool available = false;
    std::vector<std::pair<FunctionSymbol*, Term*>> const_interps;
    std::string model_string;
    std::vector<ModelBuilder::FuncInterpData> func_interps;
    std::vector<std::pair<Sort*, std::vector<Term*>>> sort_universes;
    std::vector<ModelBuilder::DivZeroEntry> div_zero_interps;
    std::vector<ModelBuilder::FpPartialEntry> fp_partial_interps;
};

struct OptStats {
    uint64_t check_calls = 0;
    uint64_t solver_checks = 0;
    uint64_t worker_builds = 0;
    uint64_t worker_reuses = 0;
    double last_time_sec = 0.0;
};

struct OptParams {
    std::string priority = "lex";       // "lex" | "box" | "pareto"
    std::string maxsat_engine = "maxres"; // "maxres" | "rc2" | "linear"
    std::string optsmt_engine = "basic";  // "basic" | "symba"
    uint32_t bisect_rounds = 64;
    bool elim_quantifiers = true;
    bool maxlex_enable = true;
    bool enable_core_rotate = true;
    bool maxres_lp_relaxation = true;
    bool elim_01 = true;
    bool pareto_cone_step = true;
    int64_t timeout_ms = 0;
    int64_t rlimit = 0;
    int64_t random_seed = 0;
    std::string logic;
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

    void push();
    void pop(uint32_t levels = 1);
    uint32_t num_scopes() const noexcept { return static_cast<uint32_t>(hard_marks_.size()); }

    void add_hard(Term* f);
    void add_hard_tracked(Term* f, Term* track_lit);
    unsigned add_soft(Term* f, const Rational& weight, std::string_view id = "");
    unsigned add_objective(Term* obj, bool is_max);
    void set_initial_value(Term* var, Term* val);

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

    WorkerState& ensure_worker(bool pure_linear_mode, bool has_maxsmt);
    void unwind_worker_pareto();
    void reset_worker();
    void copy_model_from(HelixSolver& worker,
                         const std::vector<std::pair<FunctionSymbol*, Term*>>& wconsts,
                         const std::string& wmodel_str,
                         const std::vector<ModelBuilder::FuncInterpData>& wfis,
                         const std::vector<std::pair<Sort*, std::vector<Term*>>>& wunivs,
                         const std::vector<ModelBuilder::DivZeroEntry>& wdz,
                         const std::vector<ModelBuilder::FpPartialEntry>& wfp);
    void reset_pareto();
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

    // Pareto GIA state (blocked dominated region across successive check() calls)
    bool pareto_active_ = false;
    std::vector<std::vector<OptValue>> pareto_points_;
    uint64_t pareto_epoch_ = 0;

    // Reusable incremental worker solver (lazily created, scope-synced with push/pop).
    std::unique_ptr<WorkerState> worker_;
};

} // namespace helix::opt
