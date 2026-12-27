#pragma once

#include "mcsat/bool_plugin.hpp"
#include "mcsat/conflict.hpp"
#include "mcsat/equality_sensitivity.hpp"
#include "mcsat/ff_plugin.hpp"
#include "mcsat/ite_plugin.hpp"
#include "mcsat/l2o.hpp"
#include "mcsat/mcsat_term_table.hpp"
#include "mcsat/mcsat_types.hpp"
#include "mcsat/na_plugin.hpp"
#include "mcsat/plugin.hpp"
#include "mcsat/preprocessor.hpp"
#include "mcsat/trail.hpp"
#include "mcsat/uf_plugin.hpp"
#include "mcsat/var_queue.hpp"
#include "mcsat/variable_db.hpp"
#include "util/timeout.hpp"

#include <cstdint>
#include <deque>
#include <initializer_list>
#include <memory>
#include <span>
#include <unordered_map>
#include <vector>

namespace helix::mcsat {

// Full independent MCSAT (Model-Constructing Satisfiability) solver for QF_NRA / QF_NIA / QF_NIRA.
//
// Coordinates:
//   - Hash-consed McsatTermTable (canonical polynomials, Bool connectives, ITE, internal ROOT_ATOMs)
//   - Unified Bool + Arithmetic Trail with scoped base levels & target/best value caching
//   - VSIDS VarQueue with partial Luby restarts & periodic recaching
//   - Scoped Preprocessor (equality elimination & exact model reconstruction)
//   - Modular plugins: BoolPlugin (2-WL BCP), ItePlugin, NaPlugin (LibPoly CAD + QF_NIA splitting)
//   - Full incremental push()/pop(), check_sat_assuming(), and minimal unsat-assumption extraction
class McsatSolver {
public:
    explicit McsatSolver(TerminationRequest* term_req = nullptr);
    ~McsatSolver();

    McsatSolver(const McsatSolver&) = delete;
    McsatSolver& operator=(const McsatSolver&) = delete;

    McsatTermTable& terms() noexcept { return terms_; }
    const McsatTermTable& terms() const noexcept { return terms_; }
    McsatOptions& options() noexcept { return options_; }
    const McsatOptions& options() const noexcept { return options_; }

    // Assertion & incremental stack API
    void assert_formula(TermId f);
    void assert_formulas(std::span<const TermId> fs);
    void assert_formulas(std::initializer_list<TermId> fs) {
        assert_formulas(std::span<const TermId>(fs.begin(), fs.size()));
    }
    void push();
    void pop(uint32_t levels = 1);
    void reset();

    // Solve current assertions (optionally with Boolean assumption TermIds).
    McsatStatus solve();
    McsatStatus solve_with_assumptions(std::span<const TermId> assumptions);
    McsatStatus solve_with_assumptions(std::initializer_list<TermId> assumptions) {
        return solve_with_assumptions(std::span<const TermId>(assumptions.begin(), assumptions.size()));
    }

    // After UNSAT from solve_with_assumptions: indices into `assumptions` forming an unsat core.
    const std::vector<size_t>& unsat_assumption_indices() const noexcept {
        return unsat_assumption_indices_;
    }

    // Model queries after SAT (handles both trail variables and preprocessed-out variables).
    bool get_value(TermId pos_term, McsatValue& out) const;
    McsatStatus status() const noexcept { return status_; }

    // Statistics
    uint64_t num_conflicts() const noexcept { return stats_.conflicts; }
    uint64_t num_decisions() const noexcept { return stats_.decisions; }
    uint64_t num_restarts() const noexcept { return stats_.restarts; }
    uint64_t num_lemmas() const noexcept { return stats_.lemmas; }
    uint64_t num_l2o_runs() const noexcept { return l2o_.num_runs(); }
    uint64_t num_l2o_solutions() const noexcept { return l2o_.num_solutions(); }
    uint64_t num_fm_resolutions() const noexcept { return na_plugin_ ? na_plugin_->num_fm_resolutions() : 0ULL; }
    uint64_t num_icp_contractions() const noexcept { return na_plugin_ ? na_plugin_->num_icp_contractions() : 0ULL; }
    uint64_t num_gc_runs() const noexcept { return stats_.gc_runs; }
    uint64_t num_gc_vars_reclaimed() const noexcept { return stats_.gc_vars_reclaimed; }
    uint64_t num_ext_skipped() const noexcept { return uf_plugin_ ? uf_plugin_->num_ext_skipped() : 0ULL; }
    uint32_t live_var_count() const noexcept { return var_db_.live_count(); }

    // Forces clause reduction + cross-plugin mark-and-sweep GC at base level (returns reclaimed var count).
    uint32_t force_gc_for_testing();

private:
    class SolverPluginContext;
    class SolverTrailToken;
    class SolverEvaluator;

    struct ScopeState {
        size_t def_lemmas_size = 0;
    };

    struct LubyState {
        uint32_t u = 1;
        uint32_t v = 1;
        uint32_t interval = 10;
        uint32_t threshold = 10;
        void reset(uint32_t iv) { u = 1; v = 1; interval = iv; threshold = iv; }
        void next() {
            if ((u & (~u + 1u)) == v) { ++u; v = 1; }
            else { v <<= 1; }
            threshold = v * interval;
        }
    };

    void init_plugins();
    void clear_search_state();
    void process_registration_queue();
    void flush_pending_lemmas();
    void assert_formula_raw(TermId f);

    void push_internal();
    void pop_internal();
    void backtrack_to(uint32_t level, bool update_cache);
    uint32_t partial_restart_level();
    uint32_t run_gc();
    void process_requests();
    bool propagate(bool run_learning);

    bool decide_var(VariableId var, bool force_decision);
    bool decide();
    bool decide_one_of(const std::vector<TermId>& lits, TermId decision_bound);

    uint32_t compute_backtrack_level(uint32_t conflict_level) const noexcept;
    void add_lemma(const std::vector<TermId>& lemma, TermId decision_bound);
    void analyze_conflict(uint32_t& restart_resource);
    void analyze_assumption_conflict(Conflict& conflict, int64_t extra_assump_idx);
    void notify_plugins(PluginEvent ev);
    bool check_termination() const noexcept;
    void build_reconstructed_model();

    TerminationRequest* term_req_ = nullptr;
    McsatOptions options_;
    McsatTermTable terms_;
    VariableDB var_db_;
    Trail trail_;
    VarQueue var_queue_;
    Preprocessor preprocessor_;
    EqualitySensitivity eq_sens_;
    L2O l2o_;

    std::vector<std::unique_ptr<Plugin>> plugins_;
    std::vector<std::unique_ptr<SolverPluginContext>> plugin_ctxs_;
    uint32_t bool_plugin_id_ = 0;
    uint32_t ite_plugin_id_ = 1;
    uint32_t na_plugin_id_ = 2;
    uint32_t ff_plugin_id_ = 3;
    uint32_t uf_plugin_id_ = 4;
    NaPlugin* na_plugin_ = nullptr; // non-owning typed handle into plugins_[na_plugin_id_]
    FfPlugin* ff_plugin_ = nullptr; // non-owning typed handle into plugins_[ff_plugin_id_]
    UfPlugin* uf_plugin_ = nullptr; // non-owning typed handle into plugins_[uf_plugin_id_]

    std::unique_ptr<SolverEvaluator> evaluator_;

    // Registration & plugin lemma queues
    bool processing_reg_queue_ = false;
    std::vector<TermId> pending_lemmas_;
    std::vector<std::pair<TermId, TermId>> def_lemmas_;
    size_t def_lemmas_asserted_ = 0;

    // Decision hints
    std::vector<VariableId> top_decision_vars_;
    std::deque<VariableId> hinted_decision_vars_;

    // Pending search requests
    struct SearchRequests {
        bool restart = false;
        bool gc = false;
        bool recache = false;
        uint32_t recache_round = 0;
    } req_;

    // Conflict & assumptions state
    uint32_t plugin_in_conflict_ = kAssertionSourceId;
    int32_t assumptions_decided_level_ = -1;
    std::unordered_map<uint32_t, size_t> level_to_assump_idx_;
    std::vector<size_t> unsat_assumption_indices_;
    std::vector<TermId> active_l2o_assumptions_;

    // Incremental user push/pop
    std::vector<ScopeState> user_scopes_;
    uint32_t inconsistent_push_calls_ = 0;

    // Reconstructed model values for eliminated variables (valid when status_ == SAT)
    std::unordered_map<TermId, McsatValue> elim_model_;

    McsatStatus status_ = McsatStatus::IDLE;
    uint64_t rng_state_ = 11350294ULL;
    uint32_t next_gc_var_threshold_ = 1024;

    // Stats
    struct Stats {
        uint64_t conflicts = 0;
        uint64_t decisions = 0;
        uint64_t restarts = 0;
        uint64_t lemmas = 0;
        uint64_t gc_runs = 0;
        uint64_t gc_vars_reclaimed = 0;
    } stats_;
};

} // namespace helix::mcsat
