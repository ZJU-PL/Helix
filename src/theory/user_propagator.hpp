#pragma once

#include "dpll/dpll_engine.hpp"
#include "dpll/i_theory.hpp"
#include "logic/term.hpp"

#include <cstdint>
#include <deque>
#include <functional>
#include <span>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace helix {

class CClosure;
class CCTerm;
class Clausifier;
class LinArSolve;
struct LinVar;

// User-provided theory propagator plugin attached to a HelixSolver / DPLLEngine.
//
// Supports lazy scope synchronization (push/pop), watched-expression value notifications
// (fixed), congruence equality/disequality notifications (eq/diseq), decision interception
// (decide + next_split), custom function instantiation notifications (created), final-model
// verification (final), dynamic expression registration, and justified propagations/conflicts.
class UserPropagatorTheory : public ITheory {
public:
    using PushCallback    = std::function<void(void* user_ctx, void* cb_handle)>;
    using PopCallback     = std::function<void(void* user_ctx, void* cb_handle, unsigned num_scopes)>;
    using FixedCallback   = std::function<void(void* user_ctx, void* cb_handle, Term* expr, Term* val)>;
    using FinalCallback   = std::function<void(void* user_ctx, void* cb_handle)>;
    using EqCallback      = std::function<void(void* user_ctx, void* cb_handle, Term* lhs, Term* rhs)>;
    using DiseqCallback   = std::function<void(void* user_ctx, void* cb_handle, Term* lhs, Term* rhs)>;
    using CreatedCallback   = std::function<void(void* user_ctx, void* cb_handle, Term* app)>;
    using DecideCallback    = std::function<void(void* user_ctx, void* cb_handle, Term* expr, unsigned bit, bool is_pos)>;
    using OnBindingCallback = std::function<bool(void* user_ctx, void* cb_handle, Term* quant, Term* inst)>;

    UserPropagatorTheory(DPLLEngine& engine,
                         CClosure& cc,
                         LinArSolve& linar,
                         Clausifier& clausifier);
    ~UserPropagatorTheory() override = default;

    // Lifecycle & callback registration
    void init(void* user_ctx, void* cb_handle, PushCallback push_eh, PopCallback pop_eh);
    void set_cb_handle(void* cb_handle) noexcept { cb_handle_ = cb_handle; }
    void* cb_handle() const noexcept { return cb_handle_; }
    void* user_ctx() const noexcept { return user_ctx_; }

    void set_fixed_cb(FixedCallback cb) { fixed_eh_ = std::move(cb); }
    void set_final_cb(FinalCallback cb) { final_eh_ = std::move(cb); }
    void set_eq_cb(EqCallback cb) { eq_eh_ = std::move(cb); }
    void set_diseq_cb(DiseqCallback cb) { diseq_eh_ = std::move(cb); }
    void set_created_cb(CreatedCallback cb) { created_eh_ = std::move(cb); }
    void set_decide_cb(DecideCallback cb) { decide_eh_ = std::move(cb); }
    void set_on_binding_cb(OnBindingCallback cb) { on_binding_eh_ = std::move(cb); }

    bool invoke_on_binding(Term* quant, Term* inst);

    bool is_active() const noexcept { return active_; }

    // Register a term to watch (Bool, Int, Real, BV, UF, DT, etc.) and custom function symbols
    void register_expr(Term* expr);
    void register_created_fun(FunctionSymbol* fn);

    // Actions callable from inside user callbacks (or between check_sat calls):
    //   conseq == nullptr or false_term() => emit a conflict clause justifying contradiction
    //   otherwise => propagate `conseq` justified by `fixed_deps` and `eq_deps`
    bool propagate_consequence(std::span<Term* const> fixed_deps,
                               std::span<const std::pair<Term*, Term*>> eq_deps,
                               Term* conseq);

    // Request the next decision literal & polarity (`phase`: >0 true, <0 false, 0 default).
    bool next_split(Term* expr, unsigned bit_idx, int phase);

    // Ensure all pending watched expressions registered before solve() are internalized.
    void sync_registered_exprs();

    // ITheory interface
    Clause* start_check() override;
    void end_check() override;
    Clause* set_literal(Literal lit) override;
    void backtrack_literal(Literal lit) override;
    Clause* checkpoint() override;
    Clause* final_check() override;
    Literal get_propagated_literal() override;
    Clause* get_unit_clause(Literal lit) override;
    bool select_decision(Literal& in_out_lit) override;
    void increased_decide_level(int level) override;
    void decreased_decide_level(int level) override;
    void backtrack_start() override;
    Clause* backtrack_complete() override;
    void backtrack_all() override;
    void push() override;
    void pop() override;
    std::string name() const override { return "UserPropagator"; }

private:
    struct WatchedEntry {
        Term* expr = nullptr;
        bool is_bool = false;
        Literal bool_lit;
        CCTerm* cc_term = nullptr;
        LinVar* lin_var = nullptr;
        Rational lin_offset = Rational::zero();
        Rational lin_scale = Rational::one();
    };

    struct PendingProp {
        Literal lit;
        std::vector<Literal> reasons;
    };

    struct ScopeFrame {
        size_t fixed_mark = 0;
        size_t eq_mark = 0;
        size_t diseq_mark = 0;
        size_t diseq_scan_mark = 0;
        size_t watched_mark = 0;
        size_t created_mark = 0;
        bool user_pushed = false;
    };

    void force_push();
    void push_internal_frame();
    void pop_internal_frames(size_t count);
    void internalize_watched_now(Term* expr);
    void check_fixed_non_bool();
    void check_equalities_and_disequalities();
    void notify_fixed(Term* expr, Term* val, std::vector<Literal> reasons);
    Clause* pop_pending_conflict();

    DPLLEngine& engine_;
    CClosure& cc_;
    LinArSolve& linar_;
    Clausifier& clausifier_;

    bool active_ = false;
    bool in_callback_ = false;
    bool hooks_installed_ = false;
    void* user_ctx_ = nullptr;
    void* cb_handle_ = nullptr;

    PushCallback push_eh_;
    PopCallback pop_eh_;
    FixedCallback fixed_eh_;
    FinalCallback final_eh_;
    EqCallback eq_eh_;
    DiseqCallback diseq_eh_;
    CreatedCallback created_eh_;
    DecideCallback decide_eh_;
    OnBindingCallback on_binding_eh_;

    // Watched expressions (undoable across scopes)
    std::vector<Term*> pending_register_;
    std::vector<WatchedEntry> watched_;
    std::unordered_map<Term*, size_t, TermPtrHash, TermPtrEq> expr_to_idx_;
    std::unordered_map<DPLLAtom*, std::vector<size_t>> atom_to_watched_;
    std::unordered_set<FunctionSymbol*> created_funs_;
    std::vector<Term*> created_trail_;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> created_seen_;

    // Trail of fixed watched expressions and their justification literals
    std::vector<Term*> fixed_trail_;
    std::unordered_map<Term*, std::vector<Literal>, TermPtrHash, TermPtrEq> fixed_reasons_;

    // Trail of reported equalities & disequalities (ordered pair of watched indices)
    std::vector<uint64_t> eq_trail_;
    std::unordered_set<uint64_t> reported_eqs_;
    std::vector<uint64_t> diseq_trail_;
    std::unordered_set<uint64_t> reported_diseqs_;
    uint64_t last_cc_merge_epoch_ = UINT64_MAX;
    size_t diseq_scan_pos_ = 0;

    // Scope stack (handles both user push/pop and CDCL decide levels)
    std::vector<ScopeFrame> scope_stack_;
    size_t solver_push_depth_ = 0; // number of explicit user solver.push() frames
    size_t pending_user_pushes_ = 0;

    // Queued propagations & conflicts generated by callbacks
    std::deque<PendingProp> prop_queue_;
    std::unordered_map<Literal, std::vector<Literal>, LiteralHash> prop_reasons_;
    std::deque<Clause*> pending_conflicts_;

    // Next-split decision override
    Term* next_split_expr_ = nullptr;
    unsigned next_split_bit_ = 0;
    int next_split_phase_ = 0;
};

} // namespace helix
