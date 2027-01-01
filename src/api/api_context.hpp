#pragma once

#include "helix/helix.h"

#include "logic/exceptions.hpp"
#include "logic/function_symbol.hpp"
#include "logic/print_term.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/sort.hpp"
#include "logic/term.hpp"
#include "logic/theory.hpp"
#include "option/option_map.hpp"
#include "opt/opt_context.hpp"
#include "chc/chc_solver.hpp"
#include "smtlib2/helix_solver.hpp"
#include "util/logger.hpp"

#include <atomic>
#include <cstdint>
#include <deque>
#include <memory>
#include <mutex>
#include <new>
#include <stdexcept>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <variant>
#include <vector>

namespace helix::api {

class context;
struct model_ref;

class object {
public:
    explicit object(context& c);
    virtual ~object() = default;

    object(const object&) = delete;
    object& operator=(const object&) = delete;

    context& ctx() const noexcept { return ctx_; }
    uint32_t ref_count() const noexcept { return ref_count_.load(std::memory_order_relaxed); }
    void inc_ref() noexcept { ref_count_.fetch_add(1, std::memory_order_relaxed); }
    void dec_ref() noexcept;
    void dec_ref_immediate() noexcept;

private:
    context& ctx_;
    std::atomic<uint32_t> ref_count_{0};
};

enum class ast_kind_tag : uint8_t {
    Term,
    Sort,
    FuncDecl,
    Pattern,
};

struct ast_ref final : public object {
    ast_kind_tag kind;
    Term* term = nullptr;
    Sort* sort = nullptr;
    FunctionSymbol* fun = nullptr;
    std::vector<Term*> pattern_terms;

    ast_ref(context& c, Term* t) : object(c), kind(ast_kind_tag::Term), term(t) {}
    ast_ref(context& c, Sort* s) : object(c), kind(ast_kind_tag::Sort), sort(s) {}
    ast_ref(context& c, FunctionSymbol* f) : object(c), kind(ast_kind_tag::FuncDecl), fun(f) {}
    ast_ref(context& c, std::vector<Term*> pts)
        : object(c), kind(ast_kind_tag::Pattern), pattern_terms(std::move(pts)) {}
};

struct symbol_ref {
    bool is_int = false;
    int int_val = 0;
    std::string str_val;
};

struct config_ref {
    std::vector<std::pair<std::string, std::string>> params;
};

using param_val = std::variant<bool, uint32_t, double, symbol_ref*, std::string>;

struct params_ref final : public object {
    std::vector<std::pair<std::string, param_val>> entries;
    explicit params_ref(context& c) : object(c) {}
    void set(const std::string& key, param_val val);
};

struct ctor_ref {
    std::string name;
    std::string recognizer;
    std::vector<std::string> field_names;
    std::vector<Sort*> field_sorts;
    std::vector<unsigned> sort_refs;
    // Populated after Helix_mk_datatype / Helix_mk_datatypes
    FunctionSymbol* ctor_sym = nullptr;
    FunctionSymbol* tester_sym = nullptr;
    std::vector<FunctionSymbol*> sel_syms;
};

struct ctor_list_ref {
    std::vector<ctor_ref*> ctors;
};

struct stat_entry {
    std::string key;
    bool is_uint = false;
    uint64_t uint_val = 0;
    double double_val = 0.0;
};

struct stats_ref final : public object {
    std::vector<stat_entry> entries;
    std::string raw_text;
    explicit stats_ref(context& c) : object(c) {}
};

struct ast_vector_ref final : public object {
    std::vector<ast_ref*> items;
    explicit ast_vector_ref(context& c) : object(c) {}
    ~ast_vector_ref() override;
};

struct ast_map_ref final : public object {
    std::unordered_map<ast_ref*, ast_ref*> map;
    std::vector<ast_ref*> order;
    explicit ast_map_ref(context& c) : object(c) {}
    ~ast_map_ref() override;
};

struct parser_context_ref final : public object {
    std::unique_ptr<HelixSolver> solver;
    std::vector<std::pair<Sort*, Sort*>> sort_bindings;           // tmp -> ctx
    std::vector<std::pair<FunctionSymbol*, FunctionSymbol*>> fun_bindings; // tmp -> ctx
    explicit parser_context_ref(context& c)
        : object(c), solver(std::make_unique<HelixSolver>()) {
        solver->set_option(":print-success", false);
        solver->set_option(":continue-on-error", false);
        solver->set_option(":produce-assertions", true);
        solver->theory().set_logic(Logics::all_logic());
    }
};

// ---------------------------------------------------------------------------
// Tactic / probe trees (immutable, shared between handles)
// ---------------------------------------------------------------------------
struct probe_node;
struct tactic_node;
using probe_ptr = std::shared_ptr<const probe_node>;
using tactic_ptr = std::shared_ptr<const tactic_node>;
using param_entries = std::vector<std::pair<std::string, param_val>>;

struct probe_node {
    enum class kind_t : uint8_t { Named, Const, Lt, Gt, Le, Ge, Eq, And, Or, Not };
    kind_t kind = kind_t::Named;
    std::string name;
    double value = 0.0;
    std::vector<probe_ptr> children;
};

struct tactic_node {
    enum class kind_t : uint8_t { Named, OrElse, ParOr, TryFor, When, Cond, FailIf, UsingParams };
    kind_t kind = kind_t::Named;
    std::string name;
    std::vector<tactic_ptr> children;
    probe_ptr probe;
    unsigned num = 0;
    param_entries params;
};

// Ordered constant eliminations (applied in reverse order when converting models).
using model_converter_defs = std::vector<std::pair<FunctionSymbol*, Term*>>;

struct solver_ref final : public object {
    bool owns_solver = false;
    HelixSolver* solver = nullptr;
    std::unique_ptr<HelixSolver> owned_solver;
    std::string logic_name;
    uint64_t model_epoch = 1;
    bool last_check_had_assumptions = false;
    std::vector<std::pair<Term*, Term*>> tracked_assertions; // ctx terms (assertion, track_lit)
    std::vector<size_t> tracked_marks;

    // Recursive-function axioms already asserted into `solver` (ctx symbol, scope level).
    std::vector<std::pair<FunctionSymbol*, unsigned>> rec_axioms;

    // Cube enumeration state (ctx-level literals).
    bool cube_active = false;
    std::vector<std::vector<Term*>> cube_queue;
    size_t cube_pos = 0;
    size_t cube_sig_assertions = 0;
    unsigned cube_sig_level = 0;

    // Tactic-backed solvers (Helix_mk_solver_from_tactic).
    tactic_ptr pp_tactic;
    std::unique_ptr<HelixSolver> pp_last;      // solver used by the last check (fallback/proof/core)
    model_ref* pp_model = nullptr;      // model of the last satisfiable check (ref held)
    model_converter_defs pp_mc;                // eliminations performed by the last check
    Helix_lbool pp_result = HELIX_L_UNDEF;
    std::string pp_reason;
    std::vector<Term*> pp_core;                // ctx terms (tactic mode, conservative core)
    uint64_t pp_epoch = 0;
    model_converter_defs imported_mc;          // Helix_solver_import_model_converter
    void* on_clause_user_ctx = nullptr;
    Helix_on_clause_eh on_clause_eh = nullptr;

    // User Propagator API bridge (owned by solver_ref; passed as Helix_solver_callback)
    struct user_prop_bridge {
        context* ctx = nullptr;
        solver_ref* sr = nullptr;
        void* user_ctx = nullptr;
        Helix_push_eh push_eh = nullptr;
        Helix_pop_eh pop_eh = nullptr;
        Helix_fresh_eh fresh_eh = nullptr;
        Helix_fixed_eh fixed_eh = nullptr;
        Helix_final_eh final_eh = nullptr;
        Helix_eq_eh eq_eh = nullptr;
        Helix_eq_eh diseq_eh = nullptr;
        Helix_created_eh created_eh = nullptr;
        Helix_decide_eh decide_eh = nullptr;
        Helix_on_binding_eh on_binding_eh = nullptr;
        size_t synced_funs = 0;
    };
    std::unique_ptr<user_prop_bridge> uprop;

    bool is_pp() const noexcept { return static_cast<bool>(pp_tactic); }

    solver_ref(context& c, HelixSolver* borrowed);
    solver_ref(context& c, std::unique_ptr<HelixSolver> owned);
    ~solver_ref() override;
};

struct func_entry_ref final : public object {
    std::vector<Term*> args;
    Term* value = nullptr;
    explicit func_entry_ref(context& c) : object(c) {}
};

struct func_interp_ref final : public object {
    std::shared_ptr<bool> owner_mutated;
    FunctionSymbol* fun = nullptr;
    std::vector<func_entry_ref*> entries;
    Term* else_val = nullptr;
    explicit func_interp_ref(context& c) : object(c) {}
    ~func_interp_ref() override;
};

struct model_ref final : public object {
    solver_ref* src_solver = nullptr; // inc_ref'd when user_ref_count() is enabled
    uint64_t epoch = 0;
    std::shared_ptr<bool> mutated = std::make_shared<bool>(false);
    std::string model_string;
    std::vector<std::pair<FunctionSymbol*, Term*>> const_interps; // ctx FunctionSymbol* -> ctx Term*
    std::unordered_map<FunctionSymbol*, Term*> const_interp_map;
    std::vector<std::pair<FunctionSymbol*, func_interp_ref*>> func_interps;
    std::unordered_map<FunctionSymbol*, func_interp_ref*> func_interp_map;
    std::vector<std::pair<Sort*, std::vector<Term*>>> sort_universes;
    std::unordered_map<Sort*, std::vector<Term*>> sort_universe_map;
    std::vector<ModelBuilder::DivZeroEntry> div_zero_interps;
    std::vector<ModelBuilder::FpPartialEntry> fp_partial_interps;
    std::unordered_map<FunctionSymbol*, specrels::SpecialRelationsTheory::RelModelData> specrel_models;

    explicit model_ref(context& c) : object(c) {}
    ~model_ref() override;
};

struct param_descr_entry {
    std::string name;
    Helix_param_kind kind = HELIX_PK_INVALID;
    std::string doc;
};

struct param_descrs_ref final : public object {
    std::vector<param_descr_entry> entries;
    explicit param_descrs_ref(context& c) : object(c) {}
};

struct goal_ref final : public object {
    std::vector<Term*> formulas; // ctx terms
    bool models = true;
    bool unsat_cores = false;
    bool proofs = false;
    unsigned depth = 0;
    Helix_goal_prec precision = HELIX_GOAL_PRECISE;
    bool inconsistent = false;
    model_converter_defs mc;
    model_ref* base_model = nullptr; // model found by a deciding tactic (ref held)
    explicit goal_ref(context& c) : object(c) {}
    ~goal_ref() override;
    void add(Term* f);
    void set_base_model(model_ref* m);
};

struct apply_result_ref final : public object {
    std::vector<goal_ref*> subgoals; // refs held
    explicit apply_result_ref(context& c) : object(c) {}
    ~apply_result_ref() override;
};

struct tactic_ref final : public object {
    tactic_ptr node;
    explicit tactic_ref(context& c, tactic_ptr n) : object(c), node(std::move(n)) {}
};

struct probe_ref final : public object {
    probe_ptr node;
    explicit probe_ref(context& c, probe_ptr n) : object(c), node(std::move(n)) {}
};

struct optimize_ref final : public object {
    std::unique_ptr<opt::OptContext> opt;
    model_ref* on_model_target = nullptr; // ref held when user_ref_count() is enabled
    void* on_model_user_ctx = nullptr;
    Helix_model_eh on_model_eh = nullptr;
    explicit optimize_ref(context& c, Theory& th)
        : object(c), opt(std::make_unique<opt::OptContext>(th)) {}
    ~optimize_ref() override;
};

struct fixedpoint_ref final : public object {
    std::unique_ptr<chc::ChcSolver> solver;
    explicit fixedpoint_ref(context& c, Theory& th)
        : object(c), solver(std::make_unique<chc::ChcSolver>(th)) {}
    ~fixedpoint_ref() override;
};

// Recursive function definition registered with Helix_add_rec_def (ctx terms).
struct rec_def {
    bool defined = false;
    std::vector<TermVariable*> vars;
    Term* body = nullptr;
};

// Memoized deep translator between two independent Theory arenas (used for
// Helix_translate and secondary solvers created on the same Helix_context).
class translator {
public:
    translator(Theory& src, Theory& dst) : src_(src), dst_(dst) {}

    Sort* translate_sort(Sort* s);
    FunctionSymbol* translate_fun(FunctionSymbol* f);
    Term* translate_term(Term* t);
    void clone_declarations();
    void bind_sort(Sort* src, Sort* dst) { if (src && dst) sort_map_[src] = dst; }
    void bind_fun(FunctionSymbol* src, FunctionSymbol* dst) { if (src && dst) fun_map_[src] = dst; }

private:
    void ensure_datatype_cloned(SortSymbol* ss);

    Theory& src_;
    Theory& dst_;
    std::unordered_map<Sort*, Sort*> sort_map_;
    std::unordered_map<SortSymbol*, SortSymbol*> sort_sym_map_;
    std::unordered_map<SortSymbol*, Sort*> sort_var_map_;
    std::unordered_map<FunctionSymbol*, FunctionSymbol*> fun_map_;
    std::unordered_map<Term*, Term*> term_map_;
    std::unordered_map<TermVariable*, TermVariable*> var_map_;
};

class context {
public:
    context(config_ref* cfg, bool user_rc);
    ~context();

    context(const context&) = delete;
    context& operator=(const context&) = delete;

    HelixSolver& primary_solver() noexcept { return *primary_solver_; }
    Theory& theory() noexcept { return primary_solver_->theory(); }
    OptionMap& options() noexcept { return primary_solver_->options(); }
    bool user_ref_count() const noexcept { return user_rc_; }
    bool is_destroying() const noexcept { return destroying_.load(std::memory_order_acquire); }
    void enable_concurrent_dec_ref() noexcept { concurrent_dec_ref_.store(true, std::memory_order_release); }
    bool concurrent_dec_ref() const noexcept { return concurrent_dec_ref_.load(std::memory_order_acquire); }
    void enqueue_dec_ref(object* o) noexcept;
    void flush_dec_refs() noexcept;

    void register_object(object* o);
    void unregister_and_delete(object* o) noexcept;

    ast_ref* wrap_term(Term* t);
    ast_ref* wrap_sort(Sort* s);
    ast_ref* wrap_fun(FunctionSymbol* f);
    ast_ref* wrap_pattern(std::vector<Term*> pts);
    void detach_ast(ast_ref* a) noexcept;

    symbol_ref* mk_int_symbol(int i);
    symbol_ref* mk_string_symbol(std::string_view s);
    std::string symbol_name_str(symbol_ref* s) const;

    Helix_error_code error_code() const noexcept { return error_code_; }
    void reset_error() noexcept { error_code_ = HELIX_OK; error_msg_.clear(); }
    void set_error(Helix_error_code code, std::string msg = "");
    void set_error_handler(Helix_error_handler h) noexcept { error_handler_ = h; }
    const char* get_error_msg(Helix_error_code code) const;
    void handle_exception(const std::exception& e);
    void handle_unknown_exception();

    const char* mk_external_string(std::string s);
    Helix_ast_print_mode print_mode() const noexcept { return print_mode_; }
    void set_print_mode(Helix_ast_print_mode m) noexcept { print_mode_ = m; }
    std::string format_term(Term* t) const;

    void apply_param(HelixSolver& solver, const std::string& key, const std::string& val);
    void apply_param_val(HelixSolver& solver, const std::string& key, const param_val& val);
    void apply_params(HelixSolver& solver, const params_ref& p);
    void apply_config_to(HelixSolver& solver) const;
    void update_config_param(const std::string& key, const std::string& val);

    solver_ref* mk_solver(std::string_view logic_name);
    void register_solver(solver_ref* s);
    void unregister_solver(solver_ref* s) noexcept;
    std::unique_ptr<HelixSolver> detach_solver(solver_ref* s) noexcept;

    void interrupt();

    // Syntactic bound-variable sentinel helpers (mirrors Z3's de Bruijn Z3_mk_bound).
    TermVariable* mk_bound_var(unsigned index, Sort* s);
    bool is_bound_var(Term* t, unsigned& out_index) const noexcept;

    uint32_t next_fresh_id() noexcept { return fresh_ctr_++; }

    // Same-name, different-sort API declarations (Z3Py parity) mapped to unique internal
    // FunctionSymbol names so SMT-LIB2 export remains unambiguous and valid.
    FunctionSymbol* find_fun_overload(const std::string& logical_name,
                                      std::span<Sort* const> param_sorts,
                                      Sort* return_sort) const {
        auto it = fun_overloads_.find(logical_name);
        if (it == fun_overloads_.end()) return nullptr;
        for (FunctionSymbol* f : it->second) {
            if (f->num_params() != param_sorts.size()) continue;
            if (!f->return_sort()->real_sort()->equals_sort(return_sort->real_sort())) continue;
            bool ok = true;
            for (size_t i = 0; i < param_sorts.size(); ++i) {
                if (!f->param_sorts()[i]->real_sort()->equals_sort(param_sorts[i]->real_sort())) {
                    ok = false;
                    break;
                }
            }
            if (ok) return f;
        }
        return nullptr;
    }
    void register_fun_overload(const std::string& logical_name, FunctionSymbol* f, bool mangled) {
        fun_overloads_[logical_name].push_back(f);
        if (mangled) fun_display_names_[f] = logical_name;
    }
    std::string_view decl_display_name(const FunctionSymbol* f) const noexcept {
        if (!f) return {};
        if (auto it = fun_display_names_.find(f); it != fun_display_names_.end()) {
            return it->second;
        }
        return f->name();
    }

    // Recursive functions (Helix_mk_rec_func_decl / Helix_add_rec_def).
    rec_def& declare_rec(FunctionSymbol* f) { return rec_defs_[f]; }
    const rec_def* find_rec(FunctionSymbol* f) const {
        auto it = rec_defs_.find(f);
        return it == rec_defs_.end() ? nullptr : &it->second;
    }
    bool has_rec_defs() const noexcept { return !rec_defs_.empty(); }
    const std::unordered_map<FunctionSymbol*, rec_def>& rec_defs() const noexcept { return rec_defs_; }
    void copy_rec_defs_to(context& dst, translator& tr) const {
        if (rec_defs_.empty() || &dst == this) return;
        for (const auto& [sfn, _] : rec_defs_) {
            dst.declare_rec(tr.translate_fun(sfn));
        }
        for (const auto& [sfn, srd] : rec_defs_) {
            if (!srd.defined) continue;
            FunctionSymbol* dfn = tr.translate_fun(sfn);
            rec_def& drd = dst.declare_rec(dfn);
            if (drd.defined) continue;
            drd.vars.reserve(srd.vars.size());
            for (TermVariable* v : srd.vars) {
                Term* tv = tr.translate_term(v);
                if (tv && tv->is_variable()) drd.vars.push_back(tv->as_var());
            }
            drd.body = tr.translate_term(srd.body);
            drd.defined = (drd.vars.size() == srd.vars.size() && drd.body != nullptr);
        }
    }

    // Holds a reference on `o` for the lifetime of a borrowed raw pointer when user RC is on.
    void hold(object* o) { if (o && user_rc_) o->inc_ref(); }
    void release(object* o) noexcept { if (o && user_rc_ && !is_destroying()) o->dec_ref_immediate(); }

    std::vector<FunctionSymbol*> user_prop_funs_;

private:
    std::unordered_map<FunctionSymbol*, rec_def> rec_defs_;
    bool user_rc_ = false;
    std::atomic<bool> destroying_{false};
    std::atomic<bool> concurrent_dec_ref_{false};
    bool flushing_dec_refs_ = false;
    std::mutex dec_ref_mutex_;
    std::vector<object*> pending_dec_refs_;
    std::vector<std::pair<std::string, std::string>> cfg_params_;
    std::unique_ptr<HelixSolver> primary_solver_;

    std::unordered_set<object*> live_objects_;
    std::mutex solvers_mutex_;
    std::vector<solver_ref*> active_solvers_;
    std::unordered_map<Term*, ast_ref*> term_cache_;
    std::unordered_map<Sort*, ast_ref*> sort_cache_;
    std::unordered_map<FunctionSymbol*, ast_ref*> fun_cache_;

    std::deque<symbol_ref> sym_pool_;
    std::unordered_map<int, symbol_ref*> int_syms_;
    std::unordered_map<std::string, symbol_ref*> str_syms_;

    std::unordered_map<uint64_t, TermVariable*> bound_var_cache_;
    std::unordered_map<TermVariable*, unsigned> bound_var_index_;
    std::unordered_map<std::string, std::vector<FunctionSymbol*>> fun_overloads_;
    std::unordered_map<const FunctionSymbol*, std::string> fun_display_names_;

    std::string string_buffer_;
    std::string error_msg_;
    Helix_error_code error_code_ = HELIX_OK;
    Helix_error_handler error_handler_ = nullptr;
    Helix_ast_print_mode print_mode_ = HELIX_PRINT_SMTLIB2_COMPLIANT;
    uint32_t fresh_ctr_ = 0;
};

// Conversions between opaque C handles and internal C++ types.
inline context* to_ctx(Helix_context c) noexcept { return reinterpret_cast<context*>(c); }
inline Helix_context of_ctx(context* c) noexcept { return reinterpret_cast<Helix_context>(c); }

inline config_ref* to_cfg(Helix_config c) noexcept { return reinterpret_cast<config_ref*>(c); }
inline Helix_config of_cfg(config_ref* c) noexcept { return reinterpret_cast<Helix_config>(c); }

inline symbol_ref* to_sym(Helix_symbol s) noexcept { return reinterpret_cast<symbol_ref*>(s); }
inline Helix_symbol of_sym(symbol_ref* s) noexcept { return reinterpret_cast<Helix_symbol>(s); }

inline params_ref* to_params(Helix_params p) noexcept { return reinterpret_cast<params_ref*>(p); }
inline Helix_params of_params(params_ref* p) noexcept { return reinterpret_cast<Helix_params>(p); }

inline ast_ref* to_ast_ref(Helix_ast a) noexcept { return reinterpret_cast<ast_ref*>(a); }
inline ast_ref* to_ast_ref(Helix_sort s) noexcept { return reinterpret_cast<ast_ref*>(s); }
inline ast_ref* to_ast_ref(Helix_func_decl f) noexcept { return reinterpret_cast<ast_ref*>(f); }
inline ast_ref* to_ast_ref(Helix_app a) noexcept { return reinterpret_cast<ast_ref*>(a); }
inline ast_ref* to_ast_ref(Helix_pattern p) noexcept { return reinterpret_cast<ast_ref*>(p); }

inline Helix_ast of_ast_ref(ast_ref* a) noexcept { return reinterpret_cast<Helix_ast>(a); }
inline Helix_sort of_sort_ref(ast_ref* a) noexcept { return reinterpret_cast<Helix_sort>(a); }
inline Helix_func_decl of_fun_ref(ast_ref* a) noexcept { return reinterpret_cast<Helix_func_decl>(a); }
inline Helix_app of_app_ref(ast_ref* a) noexcept { return reinterpret_cast<Helix_app>(a); }
inline Helix_pattern of_pat_ref(ast_ref* a) noexcept { return reinterpret_cast<Helix_pattern>(a); }

inline ctor_ref* to_ctor(Helix_constructor c) noexcept { return reinterpret_cast<ctor_ref*>(c); }
inline Helix_constructor of_ctor(ctor_ref* c) noexcept { return reinterpret_cast<Helix_constructor>(c); }

inline ctor_list_ref* to_ctor_list(Helix_constructor_list l) noexcept { return reinterpret_cast<ctor_list_ref*>(l); }
inline Helix_constructor_list of_ctor_list(ctor_list_ref* l) noexcept { return reinterpret_cast<Helix_constructor_list>(l); }

inline solver_ref* to_solver(Helix_solver s) noexcept { return reinterpret_cast<solver_ref*>(s); }
inline Helix_solver of_solver(solver_ref* s) noexcept { return reinterpret_cast<Helix_solver>(s); }

inline model_ref* to_model(Helix_model m) noexcept { return reinterpret_cast<model_ref*>(m); }
inline Helix_model of_model(model_ref* m) noexcept { return reinterpret_cast<Helix_model>(m); }

inline func_interp_ref* to_fi(Helix_func_interp f) noexcept { return reinterpret_cast<func_interp_ref*>(f); }
inline Helix_func_interp of_fi(func_interp_ref* f) noexcept { return reinterpret_cast<Helix_func_interp>(f); }

inline func_entry_ref* to_fe(Helix_func_entry e) noexcept { return reinterpret_cast<func_entry_ref*>(e); }
inline Helix_func_entry of_fe(func_entry_ref* e) noexcept { return reinterpret_cast<Helix_func_entry>(e); }

inline stats_ref* to_stats(Helix_stats s) noexcept { return reinterpret_cast<stats_ref*>(s); }
inline Helix_stats of_stats(stats_ref* s) noexcept { return reinterpret_cast<Helix_stats>(s); }

inline ast_vector_ref* to_ast_vec(Helix_ast_vector v) noexcept { return reinterpret_cast<ast_vector_ref*>(v); }
inline Helix_ast_vector of_ast_vec(ast_vector_ref* v) noexcept { return reinterpret_cast<Helix_ast_vector>(v); }

inline ast_map_ref* to_ast_map(Helix_ast_map m) noexcept { return reinterpret_cast<ast_map_ref*>(m); }
inline Helix_ast_map of_ast_map(ast_map_ref* m) noexcept { return reinterpret_cast<Helix_ast_map>(m); }

inline parser_context_ref* to_pc(Helix_parser_context pc) noexcept { return reinterpret_cast<parser_context_ref*>(pc); }
inline Helix_parser_context of_pc(parser_context_ref* pc) noexcept { return reinterpret_cast<Helix_parser_context>(pc); }

inline param_descrs_ref* to_pd(Helix_param_descrs p) noexcept { return reinterpret_cast<param_descrs_ref*>(p); }
inline Helix_param_descrs of_pd(param_descrs_ref* p) noexcept { return reinterpret_cast<Helix_param_descrs>(p); }
inline goal_ref* to_goal(Helix_goal g) noexcept { return reinterpret_cast<goal_ref*>(g); }
inline Helix_goal of_goal(goal_ref* g) noexcept { return reinterpret_cast<Helix_goal>(g); }
inline apply_result_ref* to_ar(Helix_apply_result r) noexcept { return reinterpret_cast<apply_result_ref*>(r); }
inline Helix_apply_result of_ar(apply_result_ref* r) noexcept { return reinterpret_cast<Helix_apply_result>(r); }
inline tactic_ref* to_tactic(Helix_tactic t) noexcept { return reinterpret_cast<tactic_ref*>(t); }
inline Helix_tactic of_tactic(tactic_ref* t) noexcept { return reinterpret_cast<Helix_tactic>(t); }
inline probe_ref* to_probe(Helix_probe p) noexcept { return reinterpret_cast<probe_ref*>(p); }
inline Helix_probe of_probe(probe_ref* p) noexcept { return reinterpret_cast<probe_ref*>(p) ? reinterpret_cast<Helix_probe>(p) : nullptr; }
inline optimize_ref* to_opt(Helix_optimize o) noexcept { return reinterpret_cast<optimize_ref*>(o); }
inline Helix_optimize of_opt(optimize_ref* o) noexcept { return reinterpret_cast<Helix_optimize>(o); }
inline fixedpoint_ref* to_fp(Helix_fixedpoint f) noexcept { return reinterpret_cast<fixedpoint_ref*>(f); }
inline Helix_fixedpoint of_fp(fixedpoint_ref* f) noexcept { return reinterpret_cast<Helix_fixedpoint>(f); }

// ---------------------------------------------------------------------------
// Cross-module helpers (defined in api_solver.cpp / api_ext.cpp / api_tactic.cpp)
// ---------------------------------------------------------------------------
Term* ctx_to_solver_term(context* ctx, solver_ref* sr, Term* t);
Term* solver_to_ctx_term(context* ctx, solver_ref* sr, Term* t);
ast_vector_ref* wrap_term_vec(context* ctx, const std::vector<Term*>& terms);
Term* eval_snapshot(Theory& th, const model_ref& mr, Term* t, bool completion, bool& ok);
// Snapshot the current model of `hs` into a fresh, solver-independent model_ref (ctx terms).
model_ref* snapshot_model(context* ctx, HelixSolver& hs, bool translate);
model_ref* copy_model(context* ctx, const model_ref& src);
void model_set_const(model_ref& m, FunctionSymbol* f, Term* v);
void merge_model_into(context* ctx, model_ref& dst, const model_ref& src);
void apply_model_converter(context* ctx, model_ref& m, const model_converter_defs& mc);
// Applies `mc` (reverse order) on top of `base` (may be null) and returns a fresh model.
model_ref* convert_model(context* ctx, const model_ref* base, const model_converter_defs& mc);
// Asserts definitional axioms of recursive functions occurring in `t` (ctx term) into `sr`.
void ensure_rec_axioms(context* ctx, solver_ref* sr, Term* t);
void drop_rec_axioms_above(solver_ref* sr, unsigned level);
bool term_uses_rec_fun(const context* ctx, Term* t);
// DIMACS rendering of a set of (ctx) formulas via Tseitin encoding.
std::string formulas_to_dimacs(context* ctx, const std::vector<Term*>& fmls, bool include_names);
// Parameter descriptors.
param_descrs_ref* mk_solver_param_descrs(context* ctx);
param_descrs_ref* mk_simplify_param_descrs(context* ctx);
bool validate_params(context* ctx, const param_entries& entries, const param_descrs_ref& d);
// Transform-then-solve solver hooks (api_tactic.cpp).
Helix_lbool pp_solver_check(context* ctx, solver_ref* sr, const std::vector<Term*>& assumptions);
void pp_solver_reset_results(solver_ref* sr);

inline Term* get_term(Helix_context c, Helix_ast a) {
    if (!a) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null ast"); return nullptr; }
    ast_ref* r = to_ast_ref(a);
    if (&r->ctx() != to_ctx(c)) {
        to_ctx(c)->set_error(HELIX_INVALID_ARG, "AST belongs to a different context");
        return nullptr;
    }
    if (r->kind != ast_kind_tag::Term || !r->term) {
        to_ctx(c)->set_error(HELIX_INVALID_ARG, "expected term AST");
        return nullptr;
    }
    return r->term;
}

inline Sort* get_sort(Helix_context c, Helix_sort s) {
    if (!s) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null sort"); return nullptr; }
    ast_ref* r = to_ast_ref(s);
    if (&r->ctx() != to_ctx(c)) {
        to_ctx(c)->set_error(HELIX_INVALID_ARG, "sort belongs to a different context");
        return nullptr;
    }
    if (r->kind != ast_kind_tag::Sort || !r->sort) {
        to_ctx(c)->set_error(HELIX_INVALID_ARG, "expected sort AST");
        return nullptr;
    }
    return r->sort;
}

inline FunctionSymbol* get_fun(Helix_context c, Helix_func_decl f) {
    if (!f) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null func_decl"); return nullptr; }
    ast_ref* r = to_ast_ref(f);
    if (&r->ctx() != to_ctx(c)) {
        to_ctx(c)->set_error(HELIX_INVALID_ARG, "func_decl belongs to a different context");
        return nullptr;
    }
    if (r->kind != ast_kind_tag::FuncDecl || !r->fun) {
        to_ctx(c)->set_error(HELIX_INVALID_ARG, "expected func_decl AST");
        return nullptr;
    }
    return r->fun;
}

inline Helix_lbool of_lbool(LBool r) noexcept {
    switch (r) {
        case LBool::SAT: return HELIX_L_TRUE;
        case LBool::UNSAT: return HELIX_L_FALSE;
        case LBool::UNKNOWN: return HELIX_L_UNDEF;
    }
    return HELIX_L_UNDEF;
}

#define HELIX_API_TRY try {
#define HELIX_API_CATCH(C, RET)                                         \
    } catch (const std::bad_alloc&) {                                   \
        if (C) ::helix::api::to_ctx(C)->set_error(HELIX_MEMOUT_FAIL, "out of memory"); \
        return RET;                                                     \
    } catch (const std::exception& _helix_ex) {                         \
        if (C) ::helix::api::to_ctx(C)->handle_exception(_helix_ex);    \
        return RET;                                                     \
    } catch (...) {                                                     \
        if (C) ::helix::api::to_ctx(C)->handle_unknown_exception();     \
        return RET;                                                     \
    }
#define HELIX_API_CATCH_VOID(C)                                         \
    } catch (const std::bad_alloc&) {                                   \
        if (C) ::helix::api::to_ctx(C)->set_error(HELIX_MEMOUT_FAIL, "out of memory"); \
        return;                                                         \
    } catch (const std::exception& _helix_ex) {                         \
        if (C) ::helix::api::to_ctx(C)->handle_exception(_helix_ex);    \
        return;                                                         \
    } catch (...) {                                                     \
        if (C) ::helix::api::to_ctx(C)->handle_unknown_exception();     \
        return;                                                         \
    }

#define HELIX_RESET_ERR(C)                                              \
    do {                                                                \
        if (!(C)) return;                                               \
        ::helix::api::to_ctx(C)->reset_error();                         \
    } while (0)

#define HELIX_RESET_ERR_RET(C, RET)                                     \
    do {                                                                \
        if (!(C)) return (RET);                                         \
        ::helix::api::to_ctx(C)->reset_error();                         \
    } while (0)

} // namespace helix::api
