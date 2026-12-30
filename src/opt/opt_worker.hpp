#pragma once

#include "opt/opt_context.hpp"
#include "opt/opt_translator.hpp"

#include <cstddef>
#include <cstdint>
#include <memory>
#include <string>
#include <vector>

namespace helix::opt {

struct OptContext::WorkerState {
    struct ScopedTempPop {
        WorkerState& ws;
        explicit ScopedTempPop(WorkerState& wstate) : ws(wstate) { ws.push_temp(); }
        ~ScopedTempPop() { ws.pop_temp(); }
    };

    struct ScopeMark {
        size_t hard_count = 0;
        size_t tracked_count = 0;
        size_t init_count = 0;
    };

    std::unique_ptr<HelixSolver> solver;
    OptTranslator tr;
    OptTranslator tr_back;

    // Configuration fingerprint.
    bool pure_linear_mode = false;
    bool has_maxsmt = false;
    bool elim_quantifiers = true;
    std::string logic;
    Logics effective_logic = Logics::all_logic();
    int64_t timeout_ms = 0;
    int64_t rlimit = 0;
    int64_t random_seed = 0;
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

    // Incremental sync state (lockstep with OptContext's push/pop stack).
    size_t synced_hard_count = 0;
    size_t synced_tracked_count = 0;
    size_t synced_init_count = 0;
    std::vector<ScopeMark> marks;

    // Persistent Pareto scope (kept open across successive check() calls for clause reuse).
    bool pareto_blocks_active = false;
    size_t pareto_blocked_count = 0;
    uint64_t pareto_epoch = 0;
    std::vector<Term*> pareto_assumps;

    WorkerState(Theory& src_th, std::unique_ptr<HelixSolver> s)
        : solver(std::move(s)),
          tr(src_th, solver->theory()),
          tr_back(solver->theory(), src_th) {}

    void push_temp() {
        tr.push();
        tr_back.push();
        solver->push(1);
    }

    void pop_temp() {
        solver->pop(1);
        tr.pop();
        tr_back.pop();
    }

    void push_scope() {
        marks.push_back({synced_hard_count, synced_tracked_count, synced_init_count});
        push_temp();
    }

    void pop_scope() {
        const ScopeMark mk = marks.back();
        marks.pop_back();
        pop_temp();
        synced_hard_count = mk.hard_count;
        synced_tracked_count = mk.tracked_count;
        synced_init_count = mk.init_count;
    }

    bool matches_config(bool lin, bool maxsmt, const OptParams& p,
                        const Logics& eff_logic, size_t cur_init_size) const {
        return pure_linear_mode == lin &&
               has_maxsmt == maxsmt &&
               elim_quantifiers == p.elim_quantifiers &&
               logic == p.logic &&
               logic_subsumes(effective_logic, eff_logic) &&
               timeout_ms == p.timeout_ms &&
               rlimit == p.rlimit &&
               random_seed == p.random_seed &&
               sat_solver == p.sat_solver &&
               sat_profile == p.sat_profile &&
               mcsat_mode == p.mcsat_mode &&
               mcsat_na_mgcd == p.mcsat_na_mgcd &&
               mcsat_na_nlsat == p.mcsat_na_nlsat &&
               mcsat_na_bound == p.mcsat_na_bound &&
               mcsat_na_bound_min == p.mcsat_na_bound_min &&
               mcsat_na_bound_max == p.mcsat_na_bound_max &&
               mcsat_l2o == p.mcsat_l2o &&
               mcsat_partial_restart == p.mcsat_partial_restart &&
               core_minimize == p.core_minimize &&
               cur_init_size >= synced_init_count;
    }

    void sync_slice(OptContext& ctx,
                    size_t tracked_end,
                    size_t hard_end,
                    size_t init_end,
                    bool clone_decls = true) {
        if (clone_decls) {
            (void)tr.clone_declarations();
        }
        while (synced_tracked_count < tracked_end) {
            const auto& [tf, tl] = ctx.tracked_[synced_tracked_count++];
            Term* wtf = apply_lra_qe_if_needed(solver->theory(), tr.translate_term(tf), elim_quantifiers);
            Term* wtl = tr.translate_term(tl);
            solver->assert_term(solver->theory().mk_implies(wtl, wtf));
        }
        while (synced_hard_count < hard_end) {
            const size_t idx = synced_hard_count++;
            if (idx < ctx.hard_is_tracked_.size() && ctx.hard_is_tracked_[idx]) continue;
            Term* hf = ctx.hard_[idx];
            Term* whf = apply_lra_qe_if_needed(solver->theory(), tr.translate_term(hf), elim_quantifiers);
            solver->assert_term(whf);
        }
        while (synced_init_count < init_end) {
            const auto& [v, val] = ctx.init_vals_[synced_init_count++];
            solver->set_initial_value(tr.translate_term(v), tr.translate_term(val));
        }
    }
};

} // namespace helix::opt
