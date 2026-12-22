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

struct solver_ref final : public object {
    bool owns_solver = false;
    HelixSolver* solver = nullptr;
    std::unique_ptr<HelixSolver> owned_solver;
    std::string logic_name;
    uint64_t model_epoch = 1;
    std::vector<std::pair<Term*, Term*>> tracked_assertions; // ctx terms (assertion, track_lit)
    std::vector<size_t> tracked_marks;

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

    explicit model_ref(context& c) : object(c) {}
    ~model_ref() override;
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
    bool is_destroying() const noexcept { return destroying_; }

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

    void interrupt();

    // Syntactic bound-variable sentinel helpers (mirrors Z3's de Bruijn Z3_mk_bound).
    TermVariable* mk_bound_var(unsigned index, Sort* s);
    bool is_bound_var(Term* t, unsigned& out_index) const noexcept;

    uint32_t next_fresh_id() noexcept { return fresh_ctr_++; }

private:
    bool user_rc_ = false;
    bool destroying_ = false;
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

inline Term* get_term(Helix_context c, Helix_ast a) {
    if (!a) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null ast"); return nullptr; }
    ast_ref* r = to_ast_ref(a);
    if (r->kind != ast_kind_tag::Term || !r->term) {
        to_ctx(c)->set_error(HELIX_INVALID_ARG, "expected term AST");
        return nullptr;
    }
    return r->term;
}

inline Sort* get_sort(Helix_context c, Helix_sort s) {
    if (!s) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null sort"); return nullptr; }
    ast_ref* r = to_ast_ref(s);
    if (r->kind != ast_kind_tag::Sort || !r->sort) {
        to_ctx(c)->set_error(HELIX_INVALID_ARG, "expected sort AST");
        return nullptr;
    }
    return r->sort;
}

inline FunctionSymbol* get_fun(Helix_context c, Helix_func_decl f) {
    if (!f) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null func_decl"); return nullptr; }
    ast_ref* r = to_ast_ref(f);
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
