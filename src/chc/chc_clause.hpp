#pragma once

#include "logic/function_symbol.hpp"
#include "logic/sort.hpp"
#include "logic/term.hpp"
#include "logic/theory.hpp"
#include "option/option_map.hpp"
#include "smtlib2/helix_solver.hpp"
#include "util/logger.hpp"
#include "util/timeout.hpp"

#include <cstdint>
#include <functional>
#include <memory>
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace helix::chc {

// =========================================================================
// Term & Formula Utility Helpers
// =========================================================================

bool sort_has_bv_rec(const Sort* s) noexcept;
bool sort_has_array_rec(const Sort* s) noexcept;
bool sort_has_dt_rec(const Sort* s) noexcept;
bool sort_has_real_rec(const Sort* s) noexcept;
bool sort_has_int_rec(const Sort* s) noexcept;
bool sort_has_string_rec(const Sort* s) noexcept;

void flatten_conjunction(Term* t, std::vector<Term*>& out);
void flatten_disjunction(Term* t, std::vector<Term*>& out);
Term* mk_conj(Theory& th, std::span<Term* const> parts);
Term* mk_disj(Theory& th, std::span<Term* const> parts);
Term* simplify_chc_term(Theory& th, Term* t);
Term* substitute_terms_map(Theory& th, Term* root,
                           const std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq>& repl);
void collect_free_vars_ordered(const Term* root, std::vector<TermVariable*>& out);
bool term_contains_var(const Term* root, const TermVariable* var);
bool term_contains_fun(const Term* root, const FunctionSymbol* fn);
bool term_has_leaked_aux_symbol(const Term* root);

// Sound under-approximation for SAT checking formulas containing top-level `forall` array
// constraints: instantiates array variables `a` to constant arrays `((as const ...) val)`
// whenever substituting `a -> const_array(val)` simplifies the `forall` body identically
// to `true`. Guarantees `(result => formula)` while preserving original variable bindings
// via explicit `(= a (const val))` conjuncts. Returns nullptr if no quantifier was eliminated.
Term* try_underapprox_array_foralls_for_sat(Theory& th, Term* formula);

// =========================================================================
// Memoized Cross-Theory AST Translator
// =========================================================================

class ChcTermTranslator {
public:
    ChcTermTranslator(Theory& src, Theory& dst) : src_(src), dst_(dst) {}

    Sort* translate_sort(Sort* s);
    FunctionSymbol* translate_fun(FunctionSymbol* f);
    Term* translate_term(Term* t);
    void clone_declarations();

    void bind_sort(Sort* src, Sort* dst) { if (src && dst) sort_map_[src] = dst; }
    void bind_fun(FunctionSymbol* src, FunctionSymbol* dst) { if (src && dst) fun_map_[src] = dst; }
    void bind_var(TermVariable* src, Term* dst) { if (src && dst) var_term_map_[src] = dst; }
    void bind_term(Term* src, Term* dst) { if (src && dst) pinned_terms_[src] = dst; }
    void clear_term_cache() { term_map_.clear(); }

private:
    void ensure_datatype_cloned(SortSymbol* ss);

    Theory& src_;
    Theory& dst_;
    std::unordered_map<Sort*, Sort*> sort_map_;
    std::unordered_map<SortSymbol*, SortSymbol*> sort_sym_map_;
    std::unordered_map<SortSymbol*, Sort*> sort_var_map_;
    std::unordered_map<FunctionSymbol*, FunctionSymbol*> fun_map_;
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> pinned_terms_;
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> term_map_;
    std::unordered_map<TermVariable*, TermVariable*> var_map_;
    std::unordered_map<TermVariable*, Term*> var_term_map_;
    uint32_t binder_depth_ = 0;
};

// =========================================================================
// Rebindable Timeout Proxy for Persistent / Resumable Engine Sessions
// =========================================================================

// Allows a persistent engine session (and all child ChcWorkerSolver / ChcPropSolver
// instances pointing to `&proxy`) to pause at the end of a time slice and cleanly
// resume under a new slice timeout in a later portfolio round without dangling pointers.
class SessionTimeoutProxy final : public TimeoutHandler {
public:
    void bind(const TimeoutHandler* active) noexcept {
        active_ = active;
        reset_cancel();
        if (active_ && active_->has_timeout()) {
            set_timeout_ms(active_->remaining_ms());
        } else {
            clear_timeout();
        }
    }

    void unbind() noexcept {
        active_ = nullptr;
        reset_cancel();
        clear_timeout();
    }

    bool is_cancelled() const noexcept override {
        return TimeoutHandler::is_cancelled() || (active_ && active_->is_cancelled());
    }

    bool is_termination_requested() const override {
        return TimeoutHandler::is_termination_requested() ||
               (active_ && active_->is_termination_requested());
    }

    bool has_resource_limit() const noexcept override {
        return active_ && active_->has_resource_limit();
    }

    uint64_t remaining_resource() const noexcept override {
        return active_ ? active_->remaining_resource() : 0ULL;
    }

    void charge_resource(uint64_t amount) const noexcept override {
        if (active_) active_->charge_resource(amount);
    }

private:
    const TimeoutHandler* active_ = nullptr;
};

class SessionTimeoutGuard {
public:
    SessionTimeoutGuard(SessionTimeoutProxy& proxy, const TimeoutHandler* active) noexcept
        : proxy_(proxy) {
        proxy_.bind(active);
    }
    ~SessionTimeoutGuard() noexcept { proxy_.unbind(); }
    SessionTimeoutGuard(const SessionTimeoutGuard&) = delete;
    SessionTimeoutGuard& operator=(const SessionTimeoutGuard&) = delete;

private:
    SessionTimeoutProxy& proxy_;
};

// =========================================================================
// Worker SMT Solver (owns isolated Theory + HelixSolver)
// =========================================================================

enum class WorkerMode : uint8_t {
    Standard = 0,
    ProofInterp = 1,
    NativeBv = 2,
    Strings = 3,
};

class ChcWorkerSolver {
public:
    ChcWorkerSolver(Theory& parent_th, WorkerMode mode = WorkerMode::Standard,
                    int64_t timeout_ms = 0, const TimeoutHandler* parent_timeout = nullptr,
                    std::string sat_solver = "auto");

    HelixSolver& solver() noexcept { return *solver_; }
    Theory& worker_theory() noexcept { return solver_->theory(); }
    Theory& parent_theory() noexcept { return parent_th_; }

    // Create a fresh uninterpreted 0-ary constant in the worker theory for a parent TermVariable.
    Term* skolemize_var(TermVariable* v, std::string_view prefix = "@sk");
    Term* to_worker(Term* parent_term);
    Term* from_worker(Term* worker_term);

    void push(uint32_t levels = 1);
    void pop(uint32_t levels = 1);
    void assert_formula(Term* parent_term);
    void assert_worker_formula(Term* worker_term);
    Term* assert_named(Term* parent_term, const std::string& label);

    LBool check_sat();
    LBool check_sat_with_fmf(int64_t fmf_timeout_ms = 0);
    LBool check_sat_assuming(std::span<Term* const> parent_assumps);
    LBool check_sat_assuming_worker(std::span<Term* const> worker_assumps);

    // Evaluate a parent term in the worker's SAT model and translate back to parent Theory.
    Term* eval(Term* parent_term);
    Term* eval_worker(Term* worker_term);

    // Compute Craig interpolants in worker and translate back to parent Theory.
    std::vector<Term*> get_interpolants(std::span<Term* const> worker_partition,
                                        std::span<const int> start_of_subtree);

    std::vector<Term*> get_unsat_assumptions_worker();

    void set_timeout_ms(int64_t ms);

    // Sync parent timeout/rlimit into the underlying HelixSolver before direct solver calls
    // (returns false if termination is already requested).
    bool prepare_budget();
    void charge_external_resource(uint64_t amount) const noexcept;
    const TimeoutHandler* parent_timeout() const noexcept { return parent_timeout_; }

private:
    void sync_cancel_from_parent();

    Theory& parent_th_;
    const TimeoutHandler* parent_timeout_ = nullptr;
    int64_t base_timeout_ms_ = 0;
    std::unique_ptr<NullLogger> logger_;
    std::unique_ptr<OptionMap> opts_;
    std::unique_ptr<HelixSolver> solver_;
    ChcTermTranslator to_worker_;
    ChcTermTranslator from_worker_;
    std::unordered_map<TermVariable*, Term*> var_to_skolem_;
    std::unordered_map<FunctionSymbol*, TermVariable*> skolem_to_var_;
    uint64_t skolem_counter_ = 0;
};

// =========================================================================
// Core CHC Intermediate Representation
// =========================================================================

struct RelSym {
    uint32_t id = 0;
    FunctionSymbol* fn = nullptr;
    std::string name;
    std::vector<Sort*> arg_sorts;
    std::vector<TermVariable*> canonical_params;

    uint32_t arity() const noexcept { return static_cast<uint32_t>(arg_sorts.size()); }
};

struct RelApp {
    uint32_t rel_id = 0;
    std::vector<Term*> args;

    bool operator==(const RelApp& o) const noexcept {
        return rel_id == o.rel_id && args == o.args;
    }
};

struct ChcProblem;

struct HornClause {
    uint32_t id = 0;
    std::optional<RelApp> head;  // std::nullopt denotes FALSE (query clause)
    std::vector<RelApp> body;
    Term* constraint = nullptr;  // Bool formula over vars
    std::vector<TermVariable*> vars;
    std::string name;

    bool is_query() const noexcept { return !head.has_value(); }
    bool is_fact() const noexcept { return body.empty() && head.has_value(); }
    bool is_linear() const noexcept { return body.size() <= 1; }
    bool is_nonlinear() const noexcept { return body.size() > 1; }

    Term* to_smt_formula(Theory& th, const ChcProblem& prob) const;
};

struct NormClause {
    HornClause clause;
    bool is_normalized = true;

    static NormClause normalize(Theory& th, const ChcProblem& prob, const HornClause& c);
};

struct ChcProblem {
    Theory* th = nullptr;
    std::vector<RelSym> rels;
    std::unordered_map<FunctionSymbol*, uint32_t> fn_to_rel;
    std::vector<HornClause> clauses;
    std::vector<FunctionSymbol*> bg_funs;

    explicit ChcProblem(Theory& theory) : th(&theory) {}

    uint32_t add_rel(FunctionSymbol* fn);
    uint32_t add_fresh_rel(std::string_view prefix, std::span<Sort* const> sorts);
    std::optional<uint32_t> find_rel(const FunctionSymbol* fn) const;
    uint32_t add_clause(HornClause c);
    void refresh_clause_vars(HornClause& c) const;

    bool has_bv() const;
    bool has_arrays() const;
    bool has_datatypes() const;
    bool has_reals() const;
    bool has_ints() const;
    bool has_strings() const;
    bool has_quantifiers_in_constraints() const;
    bool is_linear() const;
    bool has_queries() const;
};

// =========================================================================
// CHC Solution & Counterexample Representations
// =========================================================================

struct RelInvariant {
    std::vector<TermVariable*> params;
    Term* body = nullptr;
};

struct ChcSolution {
    std::unordered_map<uint32_t, RelInvariant> rel_invs;
    std::unordered_map<FunctionSymbol*, RelInvariant> fn_invs;

    void set(uint32_t rel_id, FunctionSymbol* fn,
             std::vector<TermVariable*> params, Term* body);
    const RelInvariant* find(uint32_t rel_id) const;
    const RelInvariant* find_by_fn(const FunctionSymbol* fn) const;

    // Instantiate the solution predicate for `app` (returns false_term if missing).
    Term* substitute_app(Theory& th, const ChcProblem& prob, const RelApp& app) const;
    // Format all relations in `prob` as SMT-LIB2 `(define-fun ...)` model block.
    std::string format_model(Theory& th, const ChcProblem& prob) const;
};

struct CexNode {
    uint32_t id = 0;
    uint32_t clause_id = 0;
    std::optional<RelApp> head_instance; // Concrete/ground head args if known
    std::vector<uint32_t> children;      // One per body atom in clause
    std::unordered_map<TermVariable*, Term*> model_subst;
};

struct ChcCounterexample {
    uint32_t root = 0;
    std::vector<CexNode> nodes;
    bool valid = false;

    std::string to_string(const ChcProblem& prob) const;
    Term* to_answer_term(Theory& th, const ChcProblem& prob) const;
    // Build a hyper-resolution refutation proof Term* deriving `false` from `prob`'s Horn clauses.
    Term* to_proof_term(Theory& th, const ChcProblem& prob) const;
    // Format the CHC refutation proof as a flat SMT-LIB2 `(let ...)` hyper-resolution DAG.
    std::string format_proof(Theory& th, const ChcProblem& prob, bool use_cse = true) const;
};

// =========================================================================
// Reversible BackTranslator Stack
// =========================================================================

class BackTranslator {
public:
    virtual ~BackTranslator() = default;
    virtual ChcSolution translate_solution(Theory& th, const ChcSolution& sol) const = 0;
    virtual ChcCounterexample translate_cex(Theory& th, const ChcCounterexample& cex) const = 0;
};

class BackTranslatorStack {
public:
    void push(std::unique_ptr<BackTranslator> bt) {
        if (bt) stack_.push_back(std::move(bt));
    }
    bool empty() const noexcept { return stack_.empty(); }
    size_t size() const noexcept { return stack_.size(); }
    void clear() { stack_.clear(); }

    ChcSolution translate_solution(Theory& th, ChcSolution sol) const;
    ChcCounterexample translate_cex(Theory& th, ChcCounterexample cex) const;

private:
    std::vector<std::unique_ptr<BackTranslator>> stack_;
};

class LambdaBackTranslator final : public BackTranslator {
public:
    using SolFn = std::function<ChcSolution(Theory&, const ChcSolution&)>;
    using CexFn = std::function<ChcCounterexample(Theory&, const ChcCounterexample&)>;

    LambdaBackTranslator(SolFn sfn, CexFn cfn)
        : sol_fn_(std::move(sfn)), cex_fn_(std::move(cfn)) {}

    ChcSolution translate_solution(Theory& th, const ChcSolution& sol) const override {
        return sol_fn_ ? sol_fn_(th, sol) : sol;
    }
    ChcCounterexample translate_cex(Theory& th, const ChcCounterexample& cex) const override {
        return cex_fn_ ? cex_fn_(th, cex) : cex;
    }

private:
    SolFn sol_fn_;
    CexFn cex_fn_;
};

} // namespace helix::chc
