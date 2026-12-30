#pragma once

#include "logic/rational.hpp"
#include "logic/script.hpp"
#include "model/model.hpp"
#include "smtlib2/solver_backend_state.hpp"

#include <cstdint>
#include <span>
#include <string>
#include <string_view>
#include <unordered_set>
#include <utility>
#include <vector>

namespace helix {

class FunctionSymbol;
class HelixSolver;
class LogProxy;
class OptionMap;
struct RecFunDef;
class Sort;
class StatsRegistry;
class Term;
class TermVariable;
class TerminationRequest;
class Theory;
class TimeoutHandler;

namespace sygus {
struct SygusGrammar;
} // namespace sygus

// Zero-overhead type-erased owning slot for pluggable side-engine instances stored on HelixSolver.
// Destruction invokes the deleter pointer populated by the owning sub-library at creation time,
// ensuring ~HelixSolver() in helix_cdcl never references destructors of side-engine types.
class ErasedEngineSlot {
public:
    using Deleter = void (*)(void*) noexcept;

    constexpr ErasedEngineSlot() noexcept = default;
    ErasedEngineSlot(void* ptr, Deleter deleter) noexcept : ptr_(ptr), deleter_(deleter) {}

    ~ErasedEngineSlot() noexcept { reset(); }

    ErasedEngineSlot(const ErasedEngineSlot&) = delete;
    ErasedEngineSlot& operator=(const ErasedEngineSlot&) = delete;

    ErasedEngineSlot(ErasedEngineSlot&& other) noexcept
        : ptr_(std::exchange(other.ptr_, nullptr)),
          deleter_(std::exchange(other.deleter_, nullptr)) {}

    ErasedEngineSlot& operator=(ErasedEngineSlot&& other) noexcept {
        if (this != &other) {
            reset();
            ptr_ = std::exchange(other.ptr_, nullptr);
            deleter_ = std::exchange(other.deleter_, nullptr);
        }
        return *this;
    }

    void reset() noexcept {
        if (ptr_) {
            void* p = std::exchange(ptr_, nullptr);
            Deleter d = std::exchange(deleter_, nullptr);
            if (d) d(p);
        } else {
            deleter_ = nullptr;
        }
    }

    void reset(void* ptr, Deleter deleter) noexcept {
        if (ptr_ == ptr) {
            deleter_ = deleter;
            return;
        }
        reset();
        ptr_ = ptr;
        deleter_ = deleter;
    }

    template <typename T>
    [[nodiscard]] T* as() const noexcept {
        return static_cast<T*>(ptr_);
    }

    [[nodiscard]] void* raw() const noexcept { return ptr_; }
    [[nodiscard]] explicit operator bool() const noexcept { return ptr_ != nullptr; }

    template <typename T, typename... Args>
    static ErasedEngineSlot make(Args&&... args) {
        return ErasedEngineSlot(
            new T(std::forward<Args>(args)...),
            [](void* p) noexcept { delete static_cast<T*>(p); });
    }

private:
    void* ptr_ = nullptr;
    Deleter deleter_ = nullptr;
};

enum class SideSolveStatus : uint8_t {
    UNSAT = 0,
    UNKNOWN = 1,
    SAT = 2,
    UNSUPPORTED = 3,
};

struct ChcHookResult {
    bool parsed = false;
    std::string parse_error;
    LBool status = LBool::UNKNOWN;
    std::string reason_unknown;
    bool no_rels = false;
    bool has_proof = false;
    uint64_t cegar_refinements = 0;
    uint64_t cegar_preds = 0;
    uint64_t spacer_lemmas = 0;
};

struct OptSolveResult {
    LBool status = LBool::UNKNOWN;
    bool model_available = false;
    std::string reason_unknown;
};

struct InductSolveResult {
    LBool status = LBool::UNKNOWN;
    bool has_used_indices = false;
    std::vector<uint32_t> used_assertion_indices;
};

struct FoSolveResult {
    LBool status = LBool::UNKNOWN;
    bool has_used_indices = false;
    std::vector<uint32_t> used_assertion_indices;
};

struct InprocInductRequest {
    int64_t subgoal_timeout_ms = 55;
    int64_t deep_subgoal_timeout_ms = 55;
    uint32_t max_depth = 1;
    uint32_t max_candidates = 6;
    uint32_t max_subgoal_calls = 32;
    bool enable_quickcheck = true;
};

struct InprocInductResult {
    LBool status = LBool::UNKNOWN;
    std::vector<uint32_t> used_assertion_indices;
    std::vector<Term*> proved_lemmas;
};

// Dispatch table registered by helix_core (side_engine_registry.cpp) so helix_cdcl,
// helix_induct, and helix_fo stay strictly acyclic static libraries.
struct SideEngineHooks {
    // Exists-Forall (helix_ef)
    bool (*ef_can_handle)(const Theory& th) = nullptr;
    SideSolveStatus (*ef_solve)(ErasedEngineSlot& slot,
                                Theory& th,
                                LogProxy& logger,
                                TerminationRequest* term_req,
                                std::span<Term* const> assertions,
                                std::string_view gen_mode) = nullptr;
    void (*ef_reset)(ErasedEngineSlot& slot) = nullptr;
    bool (*ef_check_assertions)(const ErasedEngineSlot& slot,
                                std::span<Term* const> assertions,
                                std::string& out_error) = nullptr;
    Term* (*ef_evaluate)(const ErasedEngineSlot& slot, Term* term) = nullptr;
    std::string (*ef_format_model)(const ErasedEngineSlot& slot) = nullptr;

    // QSAT (helix_ef)
    bool (*qsat_can_handle)(const Theory& th) = nullptr;
    SideSolveStatus (*qsat_solve)(ErasedEngineSlot& slot,
                                  Theory& th,
                                  LogProxy& logger,
                                  TerminationRequest* term_req,
                                  std::span<Term* const> assertions,
                                  uint32_t max_iters,
                                  const std::string& sat_solver) = nullptr;
    void (*qsat_reset)(ErasedEngineSlot& slot) = nullptr;
    Term* (*qsat_evaluate)(const ErasedEngineSlot& slot, Term* term) = nullptr;
    std::string (*qsat_format_model)(const ErasedEngineSlot& slot) = nullptr;

    // CHC / Fixedpoint (helix_chc)
    ChcHookResult (*chc_solve)(ErasedEngineSlot& slot,
                               Theory& th,
                               const OptionMap& options,
                               std::span<Term* const> assertions,
                               const std::unordered_set<FunctionSymbol*>& fp_rels,
                               std::span<const RecFunDef> rec_fun_defs,
                               TimeoutHandler* timeout,
                               StatsRegistry* stats,
                               uint32_t st_chc_id,
                               uint32_t time_chc_id) = nullptr;
    std::string (*chc_format_last_model)(const ErasedEngineSlot& slot) = nullptr;
    Term* (*chc_get_last_proof)(const ErasedEngineSlot& slot) = nullptr;
    std::string (*chc_format_last_proof)(const ErasedEngineSlot& slot, bool use_cse) = nullptr;

    // Optimization Modulo Theories / MaxSMT (helix_opt)
    void (*opt_create)(ErasedEngineSlot& slot, Theory& th) = nullptr;
    void (*opt_push)(ErasedEngineSlot& slot) = nullptr;
    void (*opt_pop)(ErasedEngineSlot& slot, uint32_t levels) = nullptr;
    void (*opt_add_hard)(ErasedEngineSlot& slot, Term* f, Term* track_lit) = nullptr;
    void (*opt_add_soft)(ErasedEngineSlot& slot,
                         Term* f,
                         const Rational& weight,
                         std::string_view id) = nullptr;
    unsigned (*opt_add_objective)(ErasedEngineSlot& slot, Term* term, bool is_max) = nullptr;
    void (*opt_set_initial_value)(ErasedEngineSlot& slot, Term* var, Term* val) = nullptr;
    unsigned (*opt_num_objectives)(const ErasedEngineSlot& slot) = nullptr;
    std::string (*opt_display_assignment)(const ErasedEngineSlot& slot) = nullptr;
    OptSolveResult (*opt_optimize)(ErasedEngineSlot& slot,
                                   Theory& th,
                                   const OptionMap& options,
                                   std::span<Term* const> assumptions) = nullptr;
    Term* (*opt_evaluate_in_model)(const ErasedEngineSlot& slot, Term* term) = nullptr;
    std::string (*opt_model_string)(const ErasedEngineSlot& slot) = nullptr;
    std::vector<ModelBuilder::FuncInterpData> (*opt_model_func_interps)(
        const ErasedEngineSlot& slot) = nullptr;
    std::vector<std::pair<Sort*, std::vector<Term*>>> (*opt_model_sort_universes)(
        const ErasedEngineSlot& slot) = nullptr;
    std::vector<ModelBuilder::DivZeroEntry> (*opt_model_div_zero_interps)(
        const ErasedEngineSlot& slot) = nullptr;
    std::vector<ModelBuilder::FpPartialEntry> (*opt_model_fp_partial_interps)(
        const ErasedEngineSlot& slot) = nullptr;
    std::vector<Term*> (*opt_get_unsat_core)(const ErasedEngineSlot& slot) = nullptr;

    // Structural / Integer Induction (helix_induct)
    bool (*induct_supports_unsat_cores)() noexcept = nullptr;
    InductSolveResult (*induct_solve)(ErasedEngineSlot& slot,
                                      HelixSolver& solver,
                                      std::span<Term* const> assertions,
                                      std::span<const RecFunDef> rec_fun_defs,
                                      std::span<Term* const> rec_fun_axioms,
                                      TimeoutHandler* timeout,
                                      bool enable_proof_trace,
                                      bool collect_used_indices) = nullptr;
    std::string (*induct_format_tstp_proof)(const ErasedEngineSlot& slot,
                                            std::string_view problem_name) = nullptr;

    // Finite Model Builder (helix_fmb)
    LBool (*fmb_solve)(ErasedEngineSlot& slot,
                       Theory& th,
                       std::span<Term* const> assertions,
                       TimeoutHandler* timeout) = nullptr;
    bool (*fmb_check_assertions)(const ErasedEngineSlot& slot,
                                 Theory& th,
                                 std::span<Term* const> assertions,
                                 std::string& out_error) = nullptr;
    Term* (*fmb_evaluate)(const ErasedEngineSlot& slot, Theory& th, Term* term) = nullptr;
    std::string (*fmb_format_model)(const ErasedEngineSlot& slot, Theory& th) = nullptr;
    std::vector<ModelBuilder::FuncInterpData> (*fmb_get_model_func_interps)(
        const ErasedEngineSlot& slot,
        Theory& th) = nullptr;
    std::vector<std::pair<Sort*, std::vector<Term*>>> (*fmb_get_model_sort_universes)(
        const ErasedEngineSlot& slot) = nullptr;

    // First-Order Superposition + AVATAR (helix_fo)
    bool (*fo_supports_unsat_cores)() noexcept = nullptr;
    FoSolveResult (*fo_solve)(ErasedEngineSlot& slot,
                              Theory& th,
                              std::span<Term* const> assertions,
                              bool enable_sine,
                              TimeoutHandler* timeout,
                              bool enable_proof_trace,
                              bool allow_sat,
                              bool collect_used_indices) = nullptr;
    std::string (*fo_format_tstp_proof)(const ErasedEngineSlot& slot,
                                        std::string_view problem_name) = nullptr;

    // SyGuS / Abduction / FindSynth / SyGuS-Inference (helix_sygus)
    void (*sygus_ensure)(ErasedEngineSlot& slot,
                         Theory& th,
                         OptionMap& options,
                         TimeoutHandler* timeout,
                         uint32_t stack_level) = nullptr;
    bool (*sygus_has_synth_funs)(const ErasedEngineSlot& slot) = nullptr;
    void (*sygus_push)(ErasedEngineSlot& slot, uint32_t levels) = nullptr;
    void (*sygus_pop)(ErasedEngineSlot& slot, uint32_t levels) = nullptr;
    void (*sygus_reset)(ErasedEngineSlot& slot) = nullptr;
    void (*sygus_synth_fun)(ErasedEngineSlot& slot,
                            std::string_view name,
                            std::span<TermVariable* const> params,
                            Sort* ret_sort,
                            const sygus::SygusGrammar* grammar) = nullptr;
    void (*sygus_synth_inv)(ErasedEngineSlot& slot,
                            std::string_view name,
                            std::span<TermVariable* const> params,
                            const sygus::SygusGrammar* grammar) = nullptr;
    void (*sygus_declare_var)(ErasedEngineSlot& slot, TermVariable* var) = nullptr;
    void (*sygus_add_constraint)(ErasedEngineSlot& slot, Term* constraint) = nullptr;
    void (*sygus_add_assume)(ErasedEngineSlot& slot, Term* assumption) = nullptr;
    void (*sygus_add_inv_constraint)(ErasedEngineSlot& slot,
                                     FunctionSymbol* inv_fn,
                                     FunctionSymbol* pre_fn,
                                     FunctionSymbol* trans_fn,
                                     FunctionSymbol* post_fn) = nullptr;
    bool (*sygus_set_feature)(ErasedEngineSlot& slot,
                              std::string_view feature,
                              bool enabled) = nullptr;
    SynthResult (*sygus_check_synth)(ErasedEngineSlot& slot,
                                     TimeoutHandler* timeout,
                                     std::span<Term* const> rec_fun_axioms,
                                     bool next) = nullptr;

    AbductResult (*abduct_get)(ErasedEngineSlot& slot,
                               Theory& th,
                               const OptionMap& options,
                               bool filter_sol_explicit,
                               bool grammar_use_disj_explicit,
                               TimeoutHandler* timeout,
                               std::string_view name,
                               std::span<Term* const> assertions,
                               Term* goal,
                               const sygus::SygusGrammar* grammar) = nullptr;
    AbductResult (*abduct_get_next)(ErasedEngineSlot& slot) = nullptr;

    bool (*find_synth_valid_target)(std::string_view target) = nullptr;
    Term* (*find_synth_run)(ErasedEngineSlot& slot,
                            Theory& th,
                            const OptionMap& options,
                            TimeoutHandler* timeout,
                            std::string_view target,
                            const sygus::SygusGrammar* grammar,
                            std::span<Term* const> assertions) = nullptr;
    Term* (*find_synth_next)(ErasedEngineSlot& slot) = nullptr;

    bool (*sygus_inf_try)(Theory& th,
                          const OptionMap& options,
                          TimeoutHandler* timeout,
                          std::span<Term* const> all_assertions,
                          std::span<Term* const> rec_fun_axioms,
                          int64_t budget_ms,
                          std::vector<SygusInfModelEntry>& out_entries) = nullptr;
    Term* (*sygus_inf_eval)(HelixSolver& solver,
                            Theory& th,
                            std::span<const SygusInfModelEntry> entries,
                            Term* term) = nullptr;
    std::string (*sygus_inf_format_model)(const Theory& th,
                                          const OptionMap& options,
                                          std::span<const SygusInfModelEntry> entries) = nullptr;

    // Cross-peer hooks breaking helix_fo <-> helix_induct circularity
    LBool (*run_fo_unsat_fallback)(Theory& th,
                                   std::span<Term* const> assertions,
                                   TimeoutHandler* timeout,
                                   uint64_t max_given_clauses,
                                   uint64_t max_generated_clauses,
                                   bool enable_sine,
                                   bool enable_inproc_induct) = nullptr;

    InprocInductResult (*run_inproc_induct)(HelixSolver& ind_hs,
                                            std::span<Term* const> assertions,
                                            const InprocInductRequest& req,
                                            TimeoutHandler* timeout) = nullptr;
};

// Global singleton defined in helix_cdcl (src/smtlib2/side_engine_hooks.cpp).
SideEngineHooks& side_engine_hooks() noexcept;

// Idempotent registration entrypoint defined in helix_core (src/smtlib2/side_engine_registry.cpp).
void register_all_side_engines();

} // namespace helix
