#pragma once

/*
 * Header-only C++ API layered strictly on top of the Helix C API (<helix/helix.h>).
 * Strictly follows Z3's C++ API (z3++.h) style and idioms:
 *   - RAII reference-counted handles for all objects
 *   - Implicit conversions to underlying C API handles (Helix_*)
 *   - cast_ast<T>, to_expr / to_sort / to_func_decl
 *   - Full ADL friend operator overloading for Bool, Int/Real, BitVec, and Array
 *     with symmetric integral/bool literal overloads on both sides
 *   - Natural array indexing (a[i]), function application (f(x, 1, y)),
 *     and quantifier builders (forall/exists)
 *   - Exceptions (helix::exception) controlled by set_enable_exceptions()
 *   - Zero dependencies on internal Helix headers
 *
 * Thread-Safety Contract:
 *   - Each thread must own its own helix::context (and all objects created from
 *     it). Independent contexts are completely safe to use concurrently.
 *   - Sharing a single helix::context (or its solvers/exprs/models) across
 *     threads without external synchronization is undefined behavior.
 *   - Transferring objects across threads/contexts requires explicit
 *     .translate(dst_ctx) at a synchronized point.
 *   - Cross-thread cancellation via ctx.interrupt() / solver.interrupt() is
 *     thread-safe.
 */

#include <helix/helix.h>

#include <cassert>
#include <climits>
#include <cstddef>
#include <cstdint>
#include <exception>
#include <initializer_list>
#include <iterator>
#include <ostream>
#include <string>
#include <type_traits>
#include <utility>
#include <vector>

#ifndef HELIX_THROW
#  if __cpp_exceptions || defined(_CPPUNWIND) || defined(__EXCEPTIONS)
#    define HELIX_THROW(x) throw (x)
#  else
#    define HELIX_THROW(x) ((void)0)
#  endif
#endif

namespace helix {

class exception;
class config;
class context;
class symbol;
class params;
class param_descrs;
class ast;
class sort;
class constructors;
class constructor_list;
class func_decl;
class parser_context;
class expr;
class func_entry;
class func_interp;
class model;
class parameter;
class stats;
class solver;
class optimize;
class fixedpoint;
class sygus_grammar;
class sygus;
class goal;
class apply_result;
class tactic;
class probe;
template <typename T> class ast_vector_tpl;
template <typename T> class array;
template <typename T> class cast_ast;
using ast_vector = ast_vector_tpl<ast>;
using expr_vector = ast_vector_tpl<expr>;
using sort_vector = ast_vector_tpl<sort>;
using func_decl_vector = ast_vector_tpl<func_decl>;
class ast_map;

template <typename T>
inline constexpr bool is_non_bool_integral_v = std::is_integral_v<T> && !std::is_same_v<T, bool>;

template <typename... Args>
inline constexpr bool is_mixed_func_args_v =
    (sizeof...(Args) >= 3) &&
    ((std::is_same_v<std::decay_t<Args>, expr> ||
      is_non_bool_integral_v<std::decay_t<Args>> ||
      std::is_same_v<std::decay_t<Args>, bool>) && ...) &&
    ((sizeof...(Args) >= 6) || !(std::is_same_v<std::decay_t<Args>, expr> && ...));

inline void set_param(const char* param, const char* value) {
    Helix_global_param_set(param, value);
}
inline void set_param(const char* param, bool value) {
    Helix_global_param_set(param, value ? "true" : "false");
}
inline void set_param(const char* param, int value) {
    auto s = std::to_string(value);
    Helix_global_param_set(param, s.c_str());
}
inline void reset_params() {
    Helix_global_param_reset_all();
}
inline void enable_trace(const char* tag) { Helix_enable_trace(tag); }
inline void disable_trace(const char* tag) { Helix_disable_trace(tag); }

inline void get_version(unsigned& major, unsigned& minor,
                        unsigned& build_number, unsigned& revision_number) {
    Helix_get_version(&major, &minor, &build_number, &revision_number);
}

inline std::string get_full_version() {
    return std::string(Helix_get_full_version());
}

enum check_result {
    unsat = 0,
    sat = 1,
    unknown = 2
};

inline check_result to_check_result(Helix_lbool l) noexcept {
    if (l == HELIX_L_TRUE) return sat;
    if (l == HELIX_L_FALSE) return unsat;
    return unknown;
}

inline std::ostream& operator<<(std::ostream& out, check_result r) {
    switch (r) {
        case sat: return out << "sat";
        case unsat: return out << "unsat";
        case unknown: return out << "unknown";
    }
    return out << "unknown";
}

class exception : public std::exception {
    std::string msg_;
public:
    explicit exception(const char* msg) : msg_(msg ? msg : "helix error") {}
    explicit exception(std::string msg) : msg_(std::move(msg)) {}
    const char* msg() const noexcept { return msg_.c_str(); }
    const char* what() const noexcept override { return msg_.c_str(); }
    friend std::ostream& operator<<(std::ostream& out, const exception& e) {
        return out << e.msg();
    }
};

class config {
    Helix_config cfg_;
public:
    config() : cfg_(Helix_mk_config()) {}
    ~config() { if (cfg_) Helix_del_config(cfg_); }

    config(const config&) = delete;
    config& operator=(const config&) = delete;
    config(config&& o) noexcept : cfg_(o.cfg_) { o.cfg_ = nullptr; }
    config& operator=(config&& o) noexcept {
        if (this != &o) {
            if (cfg_) Helix_del_config(cfg_);
            cfg_ = o.cfg_;
            o.cfg_ = nullptr;
        }
        return *this;
    }

    operator Helix_config() const noexcept { return cfg_; }
    void set(const char* param, const char* value) { Helix_set_param_value(cfg_, param, value); }
    void set(const char* param, bool value) { Helix_set_param_value(cfg_, param, value ? "true" : "false"); }
    void set(const char* param, int value) {
        auto s = std::to_string(value);
        Helix_set_param_value(cfg_, param, s.c_str());
    }
};

class context {
    bool enable_exceptions_ = true;
    Helix_context ctx_ = nullptr;

    void init(Helix_config cfg) {
        ctx_ = Helix_mk_context_rc(cfg);
        if (!ctx_) HELIX_THROW(exception("failed to create Helix context"));
        Helix_set_error_handler(ctx_, nullptr);
        Helix_set_ast_print_mode(ctx_, HELIX_PRINT_SMTLIB2_COMPLIANT);
    }

public:
    context() { config c; init(c); }
    explicit context(config& c) { init(c); }
    ~context() { if (ctx_) Helix_del_context(ctx_); }

    context(const context&) = delete;
    context& operator=(const context&) = delete;
    context(context&& o) noexcept : enable_exceptions_(o.enable_exceptions_), ctx_(o.ctx_) {
        o.ctx_ = nullptr;
    }
    context& operator=(context&& o) noexcept {
        if (this != &o) {
            if (ctx_) Helix_del_context(ctx_);
            enable_exceptions_ = o.enable_exceptions_;
            ctx_ = o.ctx_;
            o.ctx_ = nullptr;
        }
        return *this;
    }

    operator Helix_context() const noexcept { return ctx_; }

    // Z3-style exception controls (plus concise aliases).
    void set_enable_exceptions(bool f) noexcept { enable_exceptions_ = f; }
    bool enable_exceptions() const noexcept { return enable_exceptions_; }
    void enable_exceptions(bool f) noexcept { enable_exceptions_ = f; }
    bool exceptions_enabled() const noexcept { return enable_exceptions_; }

    Helix_error_code check_error() const {
        Helix_error_code e = Helix_get_error_code(ctx_);
        if (e != HELIX_OK && enable_exceptions_) {
            std::string msg = Helix_get_error_msg(ctx_, e);
            Helix_context_reset_error_code(ctx_);
            HELIX_THROW(exception(msg));
        }
        return e;
    }

    void check_parser_error() const { check_error(); }

    void set(const char* param, const char* value) {
        Helix_update_param_value(ctx_, param, value);
        check_error();
    }
    void set(const char* param, bool value) { set(param, value ? "true" : "false"); }
    void set(const char* param, int value) {
        auto s = std::to_string(value);
        set(param, s.c_str());
    }
    void set_print_mode(Helix_ast_print_mode mode) { Helix_set_ast_print_mode(ctx_, mode); }
    void interrupt() { Helix_interrupt(ctx_); }
    void enable_concurrent_dec_ref() { Helix_enable_concurrent_dec_ref(ctx_); }
    Helix_context detach() noexcept { Helix_context r = ctx_; ctx_ = nullptr; return r; }

    symbol str_symbol(const char* s);
    symbol int_symbol(int n);

    sort uninterpreted_sort(const char* name);
    sort uninterpreted_sort(const symbol& name);
    sort bool_sort();
    sort int_sort();
    sort real_sort();
    sort bv_sort(unsigned sz);
    sort ff_sort(const char* size);
    sort ff_sort(const std::string& size);
    sort ff_sort(uint64_t size);
    sort fpa_sort(unsigned ebits, unsigned sbits);
    template <unsigned N> sort fpa_sort();
    sort fpa_rounding_mode();
    sort array_sort(const sort& dom, const sort& rng);
    sort set_sort(const sort& s);
    sort datatype(const symbol& name, const constructors& cs);
    sort datatype(const char* name, const constructors& cs);
    sort datatype_sort(const symbol& name);
    sort datatype_sort(const char* name);
    sort_vector datatypes(unsigned n, const symbol* names, constructor_list* const* cons);
    sort tuple_sort(const char* name, unsigned n, const char* const* field_names,
                    const sort* field_sorts, func_decl& mk_decl, func_decl_vector& projs);
    sort enumeration_sort(const char* name, unsigned n, const char* const* enum_names,
                          func_decl_vector& cs, func_decl_vector& ts);
    expr variable(unsigned idx, const sort& s);

    func_decl function(const symbol& name, unsigned arity, const sort* domain, const sort& range);
    func_decl function(const char* name, unsigned arity, const sort* domain, const sort& range);
    func_decl function(const symbol& name, const sort_vector& domain, const sort& range);
    func_decl function(const char* name, const sort& domain, const sort& range);
    func_decl function(const char* name, const sort& d1, const sort& d2, const sort& range);
    func_decl function(const char* name, const sort& d1, const sort& d2, const sort& d3, const sort& range);
    func_decl function(const char* name, const sort& d1, const sort& d2, const sort& d3, const sort& d4, const sort& range);
    func_decl function(const char* name, const sort& d1, const sort& d2, const sort& d3, const sort& d4, const sort& d5, const sort& range);
    func_decl function(const char* name, const sort_vector& domain, const sort& range);
    func_decl function(const std::string& name, const sort_vector& domain, const sort& range);

    func_decl recfun(const symbol& name, unsigned arity, const sort* domain, const sort& range);
    func_decl recfun(const symbol& name, const sort_vector& domain, const sort& range);
    func_decl recfun(const char* name, const sort_vector& domain, const sort& range);
    func_decl recfun(const char* name, unsigned arity, const sort* domain, const sort& range);
    func_decl recfun(const char* name, const sort& domain, const sort& range);
    func_decl recfun(const char* name, const sort& d1, const sort& d2, const sort& range);
    void recdef(func_decl decl, const expr_vector& args, const expr& body);

    unsigned num_tactics() const { unsigned r = Helix_get_num_tactics(ctx_); check_error(); return r; }
    std::string tactic_name(unsigned i) const { const char* r = Helix_get_tactic_name(ctx_, i); check_error(); return r ? r : ""; }
    std::string tactic_description(const char* name) const { const char* r = Helix_tactic_get_descr(ctx_, name); check_error(); return r ? r : ""; }
    unsigned num_probes() const { unsigned r = Helix_get_num_probes(ctx_); check_error(); return r; }
    std::string probe_name(unsigned i) const { const char* r = Helix_get_probe_name(ctx_, i); check_error(); return r ? r : ""; }
    std::string probe_description(const char* name) const { const char* r = Helix_probe_get_descr(ctx_, name); check_error(); return r ? r : ""; }

    expr constant(const symbol& name, const sort& s);
    expr constant(const char* name, const sort& s);
    expr constant(const std::string& name, const sort& s);
    expr bool_const(const char* name);
    expr bool_const(const std::string& name);
    expr int_const(const char* name);
    expr int_const(const std::string& name);
    expr real_const(const char* name);
    expr real_const(const std::string& name);
    expr bv_const(const char* name, unsigned sz);
    expr bv_const(const std::string& name, unsigned sz);
    expr ff_const(const char* name, const sort& s);
    expr ff_const(const std::string& name, const sort& s);
    expr ff_const(const char* name, const char* size);
    expr ff_const(const std::string& name, const std::string& size);
    expr ff_const(const char* name, uint64_t size);
    expr fpa_const(const char* name, unsigned ebits, unsigned sbits);
    expr fpa_const(const std::string& name, unsigned ebits, unsigned sbits);
    expr fpa_rm_const(const char* name);
    expr fpa_rm_const(const std::string& name);
    expr fresh_const(const char* prefix, const sort& s);

    expr bool_val(bool b);
    expr int_val(int n);
    expr int_val(unsigned n);
    expr int_val(int64_t n);
    expr int_val(uint64_t n);
    expr int_val(const char* n);
    expr real_val(int n);
    expr real_val(unsigned n);
    expr real_val(int64_t n);
    expr real_val(uint64_t n);
    expr real_val(int64_t n, int64_t d);
    expr real_val(const char* n);
    expr bv_val(int n, unsigned sz);
    expr bv_val(unsigned n, unsigned sz);
    expr bv_val(int64_t n, unsigned sz);
    expr bv_val(uint64_t n, unsigned sz);
    expr bv_val(const char* n, unsigned sz);
    expr bv_val(unsigned sz, const bool* bits);
    expr ff_val(int n, const sort& s);
    expr ff_val(unsigned n, const sort& s);
    expr ff_val(int64_t n, const sort& s);
    expr ff_val(uint64_t n, const sort& s);
    expr ff_val(const char* n, const sort& s);
    expr ff_val(const std::string& n, const sort& s);
    expr ff_val(int64_t n, uint64_t size);
    expr ff_val(const char* n, const char* size);
    expr fpa_val(float v);
    expr fpa_val(double v);
    expr fpa_val(float v, const sort& s);
    expr fpa_val(double v, const sort& s);
    expr fpa_val(int v, const sort& s);
    expr num_val(int n, const sort& s);
    expr num_val(unsigned n, const sort& s);
    expr num_val(int64_t n, const sort& s);
    expr num_val(uint64_t n, const sort& s);
    expr num_val(const char* n, const sort& s);

    expr_vector parse_string(const char* str);
    expr_vector parse_file(const char* filename);
    expr_vector parse_string(const char* str, const sort_vector& sorts, const func_decl_vector& decls);
    expr_vector parse_file(const char* filename, const sort_vector& sorts, const func_decl_vector& decls);
};

class object {
protected:
    context* ctx_ = nullptr;
public:
    object() noexcept = default;
    explicit object(context& c) noexcept : ctx_(&c) {}
    object(const object& o) noexcept : ctx_(o.ctx_) {}
    object& operator=(const object& o) noexcept { ctx_ = o.ctx_; return *this; }
    virtual ~object() = default;
    context& ctx() const noexcept { assert(ctx_); return *ctx_; }
    Helix_error_code check_error() const { return ctx_ ? ctx_->check_error() : HELIX_OK; }
    friend void check_context(const object& a, const object& b) {
        assert(a.ctx_ && b.ctx_ && a.ctx_ == b.ctx_);
        (void)a; (void)b;
    }
};

class symbol : public object {
    Helix_symbol sym_ = nullptr;
public:
    symbol() = default;
    symbol(context& c, Helix_symbol s) : object(c), sym_(s) {}
    operator Helix_symbol() const noexcept { return sym_; }
    explicit operator bool() const noexcept { return sym_ != nullptr; }
    Helix_symbol_kind kind() const { return Helix_get_symbol_kind(ctx(), sym_); }
    std::string str() const {
        if (kind() == HELIX_STRING_SYMBOL) return std::string(Helix_get_symbol_string(ctx(), sym_));
        return "k!" + std::to_string(Helix_get_symbol_int(ctx(), sym_));
    }
    int to_int() const {
        int r = Helix_get_symbol_int(ctx(), sym_);
        check_error();
        return r;
    }
    friend bool operator==(const symbol& a, const symbol& b) noexcept {
        return a.sym_ == b.sym_;
    }
    friend bool operator!=(const symbol& a, const symbol& b) noexcept {
        return a.sym_ != b.sym_;
    }
    friend std::ostream& operator<<(std::ostream& out, const symbol& s) {
        return out << s.str();
    }
};

class params : public object {
    Helix_params p_ = nullptr;
public:
    explicit params(context& c) : object(c), p_(Helix_mk_params(c)) {
        Helix_params_inc_ref(ctx(), p_);
    }
    params(const params& o) : object(o), p_(o.p_) {
        if (p_) Helix_params_inc_ref(ctx(), p_);
    }
    params(params&& o) noexcept : object(o), p_(o.p_) { o.p_ = nullptr; }
    ~params() override { if (p_) Helix_params_dec_ref(ctx(), p_); }
    params& operator=(const params& o) {
        if (this != &o) {
            if (o.p_) Helix_params_inc_ref(o.ctx(), o.p_);
            if (p_) Helix_params_dec_ref(ctx(), p_);
            ctx_ = o.ctx_;
            p_ = o.p_;
        }
        return *this;
    }
    params& operator=(params&& o) noexcept {
        if (this != &o) {
            if (p_) Helix_params_dec_ref(ctx(), p_);
            ctx_ = o.ctx_;
            p_ = o.p_;
            o.p_ = nullptr;
        }
        return *this;
    }
    operator Helix_params() const noexcept { return p_; }
    void set(const char* k, bool v) { Helix_params_set_bool(ctx(), p_, ctx().str_symbol(k), v); check_error(); }
    void set(const char* k, unsigned v) { Helix_params_set_uint(ctx(), p_, ctx().str_symbol(k), v); check_error(); }
    void set(const char* k, int v) { set(k, static_cast<unsigned>(v)); }
    void set(const char* k, double v) { Helix_params_set_double(ctx(), p_, ctx().str_symbol(k), v); check_error(); }
    void set(const char* k, const symbol& v) { Helix_params_set_symbol(ctx(), p_, ctx().str_symbol(k), v); check_error(); }
    void set(const char* k, const char* v) { Helix_params_set_string(ctx(), p_, ctx().str_symbol(k), v); check_error(); }
    void validate(const param_descrs& d) const;
    std::string to_string() const { return std::string(Helix_params_to_string(ctx(), p_)); }
    friend std::ostream& operator<<(std::ostream& out, const params& p) { return out << p.to_string(); }
};

class param_descrs : public object {
    Helix_param_descrs d_ = nullptr;
    void init(Helix_param_descrs d) {
        d_ = d;
        if (d_) Helix_param_descrs_inc_ref(ctx(), d_);
    }
public:
    param_descrs(context& c, Helix_param_descrs d) : object(c) { init(d); }
    param_descrs(const param_descrs& o) : object(o) { init(o.d_); }
    param_descrs(param_descrs&& o) noexcept : object(o), d_(o.d_) { o.d_ = nullptr; }
    ~param_descrs() override { if (d_) Helix_param_descrs_dec_ref(ctx(), d_); }
    param_descrs& operator=(const param_descrs& o) {
        if (this != &o) {
            if (o.d_) Helix_param_descrs_inc_ref(o.ctx(), o.d_);
            if (d_) Helix_param_descrs_dec_ref(ctx(), d_);
            ctx_ = o.ctx_;
            d_ = o.d_;
        }
        return *this;
    }
    param_descrs& operator=(param_descrs&& o) noexcept {
        if (this != &o) {
            if (d_) Helix_param_descrs_dec_ref(ctx(), d_);
            ctx_ = o.ctx_;
            d_ = o.d_;
            o.d_ = nullptr;
        }
        return *this;
    }
    operator Helix_param_descrs() const noexcept { return d_; }
    static param_descrs simplify_param_descrs(context& c) {
        Helix_param_descrs r = Helix_simplify_get_param_descrs(c);
        c.check_error();
        return param_descrs(c, r);
    }
    static param_descrs global_param_descrs(context& c) {
        Helix_param_descrs r = Helix_get_global_param_descrs(c);
        c.check_error();
        return param_descrs(c, r);
    }
    unsigned size() const { return Helix_param_descrs_size(ctx(), d_); }
    symbol name(unsigned i) const { symbol s(ctx(), Helix_param_descrs_get_name(ctx(), d_, i)); check_error(); return s; }
    Helix_param_kind kind(const symbol& s) const { Helix_param_kind k = Helix_param_descrs_get_kind(ctx(), d_, s); check_error(); return k; }
    std::string documentation(const symbol& s) const { const char* r = Helix_param_descrs_get_documentation(ctx(), d_, s); check_error(); return r ? r : ""; }
    std::string to_string() const { return d_ ? std::string(Helix_param_descrs_to_string(ctx(), d_)) : std::string(); }
    friend std::ostream& operator<<(std::ostream& out, const param_descrs& d) { return out << d.to_string(); }
};

inline void params::validate(const param_descrs& d) const {
    check_context(*this, d);
    Helix_params_validate(ctx(), p_, d);
    check_error();
}

class ast : public object {
protected:
    Helix_ast ast_ = nullptr;
    void init(Helix_ast a) {
        ast_ = a;
        if (ast_) Helix_inc_ref(ctx(), ast_);
    }
public:
    ast() = default;
    ast(context& c) : object(c) {}
    ast(context& c, Helix_ast a) : object(c) { init(a); }
    ast(const ast& o) : object(o) { init(o.ast_); }
    ast(ast&& o) noexcept : object(o), ast_(o.ast_) { o.ast_ = nullptr; }
    ~ast() override { if (ast_) Helix_dec_ref(ctx(), ast_); }

    ast& operator=(const ast& o) {
        if (this != &o) {
            if (o.ast_) Helix_inc_ref(o.ctx(), o.ast_);
            if (ast_) Helix_dec_ref(ctx(), ast_);
            ctx_ = o.ctx_;
            ast_ = o.ast_;
        }
        return *this;
    }
    ast& operator=(ast&& o) noexcept {
        if (this != &o) {
            if (ast_) Helix_dec_ref(ctx(), ast_);
            ctx_ = o.ctx_;
            ast_ = o.ast_;
            o.ast_ = nullptr;
        }
        return *this;
    }

    operator Helix_ast() const noexcept { return ast_; }
    explicit operator bool() const noexcept { return ast_ != nullptr; }
    Helix_ast_kind kind() const { Helix_ast_kind k = Helix_get_ast_kind(ctx(), ast_); check_error(); return k; }
    unsigned id() const { return Helix_get_ast_id(ctx(), ast_); }
    unsigned hash() const { unsigned h = Helix_get_ast_hash(ctx(), ast_); check_error(); return h; }
    bool is_sort() const { return ast_ && kind() == HELIX_SORT_AST; }
    bool is_func_decl() const { return ast_ && kind() == HELIX_FUNC_DECL_AST; }
    bool is_expr() const {
        if (!ast_) return false;
        Helix_ast_kind k = kind();
        return k != HELIX_SORT_AST && k != HELIX_FUNC_DECL_AST && k != HELIX_UNKNOWN_AST;
    }
    std::string to_string() const { return ast_ ? std::string(Helix_ast_to_string(ctx(), ast_)) : std::string(); }
    friend bool eq(const ast& a, const ast& b);
    friend std::ostream& operator<<(std::ostream& out, const ast& a) { return out << a.to_string(); }
};

inline bool eq(const ast& a, const ast& b) {
    return Helix_is_eq_ast(a.ctx(), a.ast_, b.ast_);
}

class sort : public ast {
public:
    sort() = default;
    sort(context& c) : ast(c) {}
    sort(context& c, Helix_sort s) : ast(c, s ? Helix_sort_to_ast(c, s) : nullptr) {}
    sort(context& c, Helix_ast a) : ast(c, a) {}
    operator Helix_sort() const noexcept { return ast_ ? Helix_to_sort(ctx(), ast_) : nullptr; }

    unsigned id() const { unsigned r = Helix_get_sort_id(ctx(), *this); check_error(); return r; }
    Helix_sort_kind sort_kind() const { return Helix_get_sort_kind(ctx(), *this); }
    symbol name() const { return symbol(ctx(), Helix_get_sort_name(ctx(), *this)); }
    bool is_bool() const { return sort_kind() == HELIX_BOOL_SORT; }
    bool is_int() const { return sort_kind() == HELIX_INT_SORT; }
    bool is_real() const { return sort_kind() == HELIX_REAL_SORT; }
    bool is_arith() const { return is_int() || is_real(); }
    bool is_bv() const { return sort_kind() == HELIX_BV_SORT; }
    bool is_fpa() const { return sort_kind() == HELIX_FLOATING_POINT_SORT; }
    bool is_fpa_rm() const { return sort_kind() == HELIX_ROUNDING_MODE_SORT; }
    bool is_array() const { return sort_kind() == HELIX_ARRAY_SORT; }
    bool is_datatype() const { return sort_kind() == HELIX_DATATYPE_SORT; }
    bool is_finite_field() const { return sort_kind() == HELIX_FINITE_FIELD_SORT; }
    unsigned bv_size() const { unsigned r = Helix_get_bv_sort_size(ctx(), *this); check_error(); return r; }
    std::string ff_size() const {
        const char* r = Helix_get_finite_field_sort_size(ctx(), *this);
        check_error();
        return r ? r : "";
    }
    unsigned fpa_ebits() const { unsigned r = Helix_fpa_get_ebits(ctx(), *this); check_error(); return r; }
    unsigned fpa_sbits() const { unsigned r = Helix_fpa_get_sbits(ctx(), *this); check_error(); return r; }
    sort array_domain() const { sort r(ctx(), Helix_get_array_sort_domain(ctx(), *this)); check_error(); return r; }
    sort array_range() const { sort r(ctx(), Helix_get_array_sort_range(ctx(), *this)); check_error(); return r; }
    func_decl_vector constructors() const;
    func_decl_vector recognizers() const;
    std::string to_string() const { return ast_ ? std::string(Helix_sort_to_string(ctx(), *this)) : std::string(); }
    friend bool operator==(const sort& a, const sort& b) { return Helix_is_eq_sort(a.ctx(), a, b); }
    friend bool operator!=(const sort& a, const sort& b) { return !(a == b); }
    friend std::ostream& operator<<(std::ostream& out, const sort& s) { return out << s.to_string(); }
};

class func_decl : public ast {
    expr to_arg_expr(const expr& e) const;
    template <typename T, std::enable_if_t<is_non_bool_integral_v<T>, int> = 0>
    expr to_arg_expr(unsigned i, T v) const;
    expr to_arg_expr(unsigned i, bool v) const;
public:
    func_decl() = default;
    func_decl(context& c) : ast(c) {}
    func_decl(context& c, Helix_func_decl f) : ast(c, f ? Helix_func_decl_to_ast(c, f) : nullptr) {}
    operator Helix_func_decl() const noexcept { return ast_ ? Helix_to_func_decl(ctx(), ast_) : nullptr; }

    symbol name() const { return symbol(ctx(), Helix_get_decl_name(ctx(), *this)); }
    Helix_decl_kind decl_kind() const { return Helix_get_decl_kind(ctx(), *this); }
    unsigned arity() const { return Helix_get_arity(ctx(), *this); }
    unsigned num_parameters() const { unsigned r = Helix_get_decl_num_parameters(ctx(), *this); check_error(); return r; }
    parameter operator[](unsigned i) const;
    bool is_const() const { return arity() == 0; }
    sort domain(unsigned i) const { sort r(ctx(), Helix_get_domain(ctx(), *this, i)); check_error(); return r; }
    sort range() const { sort r(ctx(), Helix_get_range(ctx(), *this)); check_error(); return r; }
    func_decl transitive_closure() const {
        func_decl r(ctx(), Helix_mk_transitive_closure(ctx(), *this));
        check_error();
        return r;
    }
    func_decl_vector accessors() const;
    std::string to_string() const { return ast_ ? std::string(Helix_func_decl_to_string(ctx(), *this)) : std::string(); }

    friend bool operator==(const func_decl& a, const func_decl& b) { return Helix_is_eq_func_decl(a.ctx(), a, b); }
    friend bool operator!=(const func_decl& a, const func_decl& b) { return !(a == b); }
    friend std::ostream& operator<<(std::ostream& out, const func_decl& f) { return out << f.to_string(); }

    expr operator()() const;
    expr operator()(unsigned n, const expr* args) const;
    expr operator()(const expr_vector& args) const;
    expr operator()(const expr& a) const;
    expr operator()(const expr& a1, const expr& a2) const;
    expr operator()(const expr& a1, const expr& a2, const expr& a3) const;
    expr operator()(const expr& a1, const expr& a2, const expr& a3, const expr& a4) const;
    expr operator()(const expr& a1, const expr& a2, const expr& a3, const expr& a4, const expr& a5) const;
    template <typename T, std::enable_if_t<is_non_bool_integral_v<T> || std::is_same_v<T, bool>, int> = 0>
    expr operator()(T a) const;
    template <typename T, std::enable_if_t<is_non_bool_integral_v<T> || std::is_same_v<T, bool>, int> = 0>
    expr operator()(const expr& a1, T a2) const;
    template <typename T, std::enable_if_t<is_non_bool_integral_v<T> || std::is_same_v<T, bool>, int> = 0>
    expr operator()(T a1, const expr& a2) const;
    template <typename T1, typename T2,
              std::enable_if_t<(is_non_bool_integral_v<T1> || std::is_same_v<T1, bool>) &&
                               (is_non_bool_integral_v<T2> || std::is_same_v<T2, bool>), int> = 0>
    expr operator()(T1 a1, T2 a2) const;
    template <typename... Args, std::enable_if_t<is_mixed_func_args_v<Args...>, int> = 0>
    expr operator()(const Args&... args) const;
};

class parser_context : public object {
    Helix_parser_context pc_ = nullptr;
    void init(Helix_parser_context pc) {
        pc_ = pc;
        if (pc_) Helix_parser_context_inc_ref(ctx(), pc_);
    }
public:
    explicit parser_context(context& c) : object(c) {
        init(Helix_mk_parser_context(c));
        check_error();
    }
    parser_context(const parser_context& o) : object(o) { init(o.pc_); }
    parser_context(parser_context&& o) noexcept : object(o), pc_(o.pc_) { o.pc_ = nullptr; }
    ~parser_context() override { if (pc_) Helix_parser_context_dec_ref(ctx(), pc_); }
    parser_context& operator=(const parser_context& o) {
        if (this != &o) {
            if (o.pc_) Helix_parser_context_inc_ref(o.ctx(), o.pc_);
            if (pc_) Helix_parser_context_dec_ref(ctx(), pc_);
            ctx_ = o.ctx_;
            pc_ = o.pc_;
        }
        return *this;
    }
    parser_context& operator=(parser_context&& o) noexcept {
        if (this != &o) {
            if (pc_) Helix_parser_context_dec_ref(ctx(), pc_);
            ctx_ = o.ctx_;
            pc_ = o.pc_;
            o.pc_ = nullptr;
        }
        return *this;
    }
    explicit operator bool() const noexcept { return pc_ != nullptr; }
    operator Helix_parser_context() const noexcept { return pc_; }

    void add_sort(const sort& s) {
        check_context(*this, s);
        Helix_parser_context_add_sort(ctx(), pc_, s);
        check_error();
    }
    void add_decl(const func_decl& f) {
        check_context(*this, f);
        Helix_parser_context_add_decl(ctx(), pc_, f);
        check_error();
    }
    // Compatibility overload matching z3++.h (where add_sort is overloaded for func_decl).
    void add_sort(const func_decl& f) { add_decl(f); }
    expr_vector parse_string(const char* s);
};

class expr : public ast {
public:
    expr() = default;
    expr(context& c) : ast(c) {}
    expr(context& c, Helix_ast a) : ast(c, a) {}

    sort get_sort() const { sort r(ctx(), Helix_get_sort(ctx(), ast_)); check_error(); return r; }
    bool is_bool() const { return get_sort().is_bool(); }
    bool is_int() const { return get_sort().is_int(); }
    bool is_real() const { return get_sort().is_real(); }
    bool is_arith() const { return get_sort().is_arith(); }
    bool is_bv() const { return get_sort().is_bv(); }
    bool is_fpa() const { return get_sort().is_fpa(); }
    bool is_fpa_rm() const { return get_sort().is_fpa_rm(); }
    bool is_array() const { return get_sort().is_array(); }
    bool is_datatype() const { return get_sort().is_datatype(); }
    bool is_finite_field() const { return get_sort().is_finite_field(); }
    bool is_numeral() const { return Helix_is_numeral_ast(ctx(), ast_); }
    bool is_app() const { return Helix_is_app(ctx(), ast_); }
    bool is_var() const { return kind() == HELIX_VAR_AST; }
    bool is_const() const { return is_app() && num_args() == 0; }
    bool is_quantifier() const { return kind() == HELIX_QUANTIFIER_AST; }
    bool is_forall() const { return Helix_is_quantifier_forall(ctx(), ast_); }
    bool is_exists() const { return Helix_is_quantifier_exists(ctx(), ast_); }
    bool is_lambda() const { return Helix_is_lambda(ctx(), ast_); }
    bool is_well_sorted() const { bool r = Helix_is_well_sorted(ctx(), ast_); check_error(); return r; }

    bool is_true() const { return bool_value() == HELIX_L_TRUE; }
    bool is_false() const { return bool_value() == HELIX_L_FALSE; }
    bool is_not() const { return is_app() && decl().decl_kind() == HELIX_OP_NOT; }
    bool is_and() const { return is_app() && decl().decl_kind() == HELIX_OP_AND; }
    bool is_or() const { return is_app() && decl().decl_kind() == HELIX_OP_OR; }
    bool is_xor() const { return is_app() && decl().decl_kind() == HELIX_OP_XOR; }
    bool is_implies() const { return is_app() && decl().decl_kind() == HELIX_OP_IMPLIES; }
    bool is_eq() const { return is_app() && decl().decl_kind() == HELIX_OP_EQ; }
    bool is_ite() const { return is_app() && decl().decl_kind() == HELIX_OP_ITE; }
    bool is_distinct() const { return is_app() && decl().decl_kind() == HELIX_OP_DISTINCT; }
    Helix_lbool bool_value() const { return Helix_get_bool_value(ctx(), ast_); }
    bool as_bool() const { return bool_value() == HELIX_L_TRUE; }

    operator Helix_app() const { assert(is_app()); return Helix_to_app(ctx(), ast_); }

    func_decl decl() const {
        Helix_app ap = Helix_to_app(ctx(), ast_);
        check_error();
        func_decl f(ctx(), Helix_get_app_decl(ctx(), ap));
        check_error();
        return f;
    }
    unsigned num_args() const {
        Helix_app ap = Helix_to_app(ctx(), ast_);
        check_error();
        return Helix_get_app_num_args(ctx(), ap);
    }
    expr arg(unsigned i) const {
        Helix_app ap = Helix_to_app(ctx(), ast_);
        check_error();
        expr r(ctx(), Helix_get_app_arg(ctx(), ap, i));
        check_error();
        return r;
    }
    expr_vector args() const;
    class iterator {
        const expr* e_;
        unsigned idx_;
    public:
        using iterator_category = std::input_iterator_tag;
        using value_type = expr;
        using difference_type = std::ptrdiff_t;
        using pointer = const expr*;
        using reference = expr;
        iterator(const expr* e, unsigned i) noexcept : e_(e), idx_(i) {}
        bool operator==(const iterator& o) const noexcept { return idx_ == o.idx_; }
        bool operator!=(const iterator& o) const noexcept { return idx_ != o.idx_; }
        iterator& operator++() noexcept { ++idx_; return *this; }
        iterator operator++(int) noexcept { iterator tmp = *this; ++idx_; return tmp; }
        expr operator*() const { return e_->arg(idx_); }
    };
    iterator begin() const noexcept { return iterator(this, 0); }
    iterator end() const { return iterator(this, num_args()); }

    unsigned index() const { unsigned r = Helix_get_index_value(ctx(), ast_); check_error(); return r; }
    expr body() const { expr r(ctx(), Helix_get_quantifier_body(ctx(), ast_)); check_error(); return r; }
    unsigned num_bound() const { unsigned r = Helix_get_quantifier_num_bound(ctx(), ast_); check_error(); return r; }
    symbol bound_name(unsigned i) const { symbol r(ctx(), Helix_get_quantifier_bound_name(ctx(), ast_, i)); check_error(); return r; }
    sort bound_sort(unsigned i) const { sort r(ctx(), Helix_get_quantifier_bound_sort(ctx(), ast_, i)); check_error(); return r; }
    unsigned num_patterns() const { unsigned r = Helix_get_quantifier_num_patterns(ctx(), ast_); check_error(); return r; }
    expr pattern(unsigned i) const {
        Helix_pattern p = Helix_get_quantifier_pattern_ast(ctx(), ast_, i);
        check_error();
        expr r(ctx(), Helix_pattern_to_ast(ctx(), p));
        check_error();
        return r;
    }
    unsigned hi() const {
        func_decl d = decl();
        assert(d.num_parameters() == 2);
        int r = Helix_get_decl_int_parameter(ctx(), d, 0);
        check_error();
        return static_cast<unsigned>(r);
    }
    unsigned lo() const {
        func_decl d = decl();
        assert(d.num_parameters() == 2);
        int r = Helix_get_decl_int_parameter(ctx(), d, 1);
        check_error();
        return static_cast<unsigned>(r);
    }

    bool is_numeral_i(int& i) const { bool r = Helix_get_numeral_int(ctx(), ast_, &i); check_error(); return r; }
    bool is_numeral_u(unsigned& u) const { bool r = Helix_get_numeral_uint(ctx(), ast_, &u); check_error(); return r; }
    bool is_numeral_i64(int64_t& i) const { bool r = Helix_get_numeral_int64(ctx(), ast_, &i); check_error(); return r; }
    bool is_numeral_u64(uint64_t& u) const { bool r = Helix_get_numeral_uint64(ctx(), ast_, &u); check_error(); return r; }
    bool is_numeral(double& d) const {
        if (!is_numeral()) return false;
        double v = Helix_get_numeral_double(ctx(), ast_);
        if (check_error() != HELIX_OK) return false;
        d = v;
        return true;
    }
    bool is_numeral(std::string& s) const {
        if (!is_numeral()) return false;
        const char* r = Helix_get_numeral_string(ctx(), ast_);
        if (check_error() != HELIX_OK) return false;
        s = r;
        return true;
    }
    bool is_numeral(std::string& s, unsigned precision) const {
        if (!is_numeral()) return false;
        const char* r = Helix_get_numeral_decimal_string(ctx(), ast_, precision);
        if (check_error() != HELIX_OK) return false;
        s = r;
        return true;
    }
    bool as_binary(std::string& s) const {
        if (!is_numeral()) return false;
        const char* r = Helix_get_numeral_binary_string(ctx(), ast_);
        if (check_error() != HELIX_OK) return false;
        s = r;
        return true;
    }

    int get_numeral_int() const {
        int v = 0;
        bool ok = Helix_get_numeral_int(ctx(), ast_, &v);
        check_error();
        if (!ok && ctx().enable_exceptions()) HELIX_THROW(exception("not a 32-bit integer numeral"));
        return v;
    }
    unsigned get_numeral_uint() const {
        unsigned v = 0;
        bool ok = Helix_get_numeral_uint(ctx(), ast_, &v);
        check_error();
        if (!ok && ctx().enable_exceptions()) HELIX_THROW(exception("not a 32-bit unsigned numeral"));
        return v;
    }
    int64_t get_numeral_int64() const {
        int64_t v = 0;
        bool ok = Helix_get_numeral_int64(ctx(), ast_, &v);
        check_error();
        if (!ok && ctx().enable_exceptions()) HELIX_THROW(exception("not a 64-bit integer numeral"));
        return v;
    }
    uint64_t get_numeral_uint64() const {
        uint64_t v = 0;
        bool ok = Helix_get_numeral_uint64(ctx(), ast_, &v);
        check_error();
        if (!ok && ctx().enable_exceptions()) HELIX_THROW(exception("not a 64-bit unsigned numeral"));
        return v;
    }
    int64_t as_int64() const { return get_numeral_int64(); }
    uint64_t as_uint64() const { return get_numeral_uint64(); }
    double as_double() const { double d = Helix_get_numeral_double(ctx(), ast_); check_error(); return d; }
    double get_numeral_double() const { return as_double(); }
    std::string get_numeral_string() const {
        std::string s = Helix_get_numeral_string(ctx(), ast_);
        check_error();
        return s;
    }
    std::string get_decimal_string() const { return get_numeral_string(); }
    std::string get_decimal_string(unsigned precision) const {
        std::string s = Helix_get_numeral_decimal_string(ctx(), ast_, precision);
        check_error();
        return s;
    }
    expr numerator() const { expr r(ctx(), Helix_get_numerator(ctx(), ast_)); check_error(); return r; }
    expr denominator() const { expr r(ctx(), Helix_get_denominator(ctx(), ast_)); check_error(); return r; }

    expr simplify() const { expr r(ctx(), Helix_simplify(ctx(), ast_)); check_error(); return r; }
    expr simplify(const params& p) const { expr r(ctx(), Helix_simplify_ex(ctx(), ast_, p)); check_error(); return r; }
    expr substitute(const expr_vector& from, const expr_vector& to) const;
    expr substitute(const expr& from, const expr& to) const;
    expr substitute(const expr_vector& to) const { return substitute_vars(to); }
    expr substitute(const func_decl_vector& funs, const expr_vector& bodies) const;
    expr substitute_vars(const expr_vector& to) const;
    expr update(const expr_vector& new_args) const;
    expr update(unsigned n, const expr* new_args) const;
    expr update_field(const func_decl& field_access, const expr& new_value) const;
    expr bit2bool(unsigned i) const;
    expr extract(unsigned hi, unsigned lo) const {
        expr r(ctx(), Helix_mk_extract(ctx(), hi, lo, ast_));
        check_error();
        return r;
    }
    expr repeat(unsigned i) const { expr r(ctx(), Helix_mk_repeat(ctx(), i, ast_)); check_error(); return r; }
    expr rotate_left(unsigned i) const { expr r(ctx(), Helix_mk_rotate_left(ctx(), i, ast_)); check_error(); return r; }
    expr rotate_right(unsigned i) const { expr r(ctx(), Helix_mk_rotate_right(ctx(), i, ast_)); check_error(); return r; }
    expr ext_rotate_left(const expr& n) const;
    expr ext_rotate_right(const expr& n) const;
    expr zext(unsigned i) const { expr r(ctx(), Helix_mk_zero_ext(ctx(), i, ast_)); check_error(); return r; }
    expr sext(unsigned i) const { expr r(ctx(), Helix_mk_sign_ext(ctx(), i, ast_)); check_error(); return r; }
    expr translate(context& target) const {
        expr r(target, Helix_translate(ctx(), ast_, target));
        target.check_error();
        return r;
    }

    // Array indexing: a[i] -> select(a, i)
    expr operator[](const expr& i) const;
    template <typename T, std::enable_if_t<is_non_bool_integral_v<T>, int> = 0>
    expr operator[](T i) const;

    // Z3-style ADL friend operator declarations
    friend expr operator!(const expr& a);
    friend expr operator&&(const expr& a, const expr& b);
    friend expr operator&&(const expr& a, bool b);
    friend expr operator&&(bool a, const expr& b);
    friend expr operator||(const expr& a, const expr& b);
    friend expr operator||(const expr& a, bool b);
    friend expr operator||(bool a, const expr& b);
    friend expr implies(const expr& a, const expr& b);
    friend expr implies(const expr& a, bool b);
    friend expr implies(bool a, const expr& b);
    friend expr iff(const expr& a, const expr& b);
    friend expr iff(const expr& a, bool b);
    friend expr iff(bool a, const expr& b);
    friend expr ite(const expr& c, const expr& t, const expr& e);
    friend expr distinct(const expr_vector& args);
    friend expr mk_and(const expr_vector& args);
    friend expr mk_or(const expr_vector& args);
    friend expr mk_xor(const expr_vector& args);
    friend expr sum(const expr_vector& args);
    friend expr concat(const expr& a, const expr& b);
    friend expr concat(const expr_vector& args);
    friend expr operator==(const expr& a, const expr& b);
    friend expr operator!=(const expr& a, const expr& b);
    friend expr operator-(const expr& a);
    friend expr operator+(const expr& a, const expr& b);
    friend expr operator-(const expr& a, const expr& b);
    friend expr operator*(const expr& a, const expr& b);
    friend expr operator/(const expr& a, const expr& b);
    friend expr operator%(const expr& a, const expr& b);
    friend expr mod(const expr& a, const expr& b);
    friend expr rem(const expr& a, const expr& b);
    friend expr operator<(const expr& a, const expr& b);
    friend expr operator<=(const expr& a, const expr& b);
    friend expr operator>(const expr& a, const expr& b);
    friend expr operator>=(const expr& a, const expr& b);
    friend expr operator~(const expr& a);
    friend expr operator&(const expr& a, const expr& b);
    friend expr operator|(const expr& a, const expr& b);
    friend expr operator^(const expr& a, const expr& b);
};

// =========================================================================
// cast_ast<T> & Z3-style conversion helpers
// =========================================================================

inline expr to_expr(context& c, Helix_ast a) {
    expr r(c, a);
    c.check_error();
    return r;
}

inline sort to_sort(context& c, Helix_sort s) {
    sort r(c, s);
    c.check_error();
    return r;
}

inline sort to_sort(context& c, Helix_ast a) {
    sort r(c, Helix_to_sort(c, a));
    c.check_error();
    return r;
}

inline func_decl to_func_decl(context& c, Helix_func_decl f) {
    func_decl r(c, f);
    c.check_error();
    return r;
}

inline func_decl to_func_decl(context& c, Helix_ast a) {
    func_decl r(c, Helix_to_func_decl(c, a));
    c.check_error();
    return r;
}

template <>
class cast_ast<ast> {
public:
    ast operator()(context& c, Helix_ast a) const { return ast(c, a); }
};

template <>
class cast_ast<expr> {
public:
    expr operator()(context& c, Helix_ast a) const { return expr(c, a); }
};

template <>
class cast_ast<sort> {
public:
    sort operator()(context& c, Helix_ast a) const { return to_sort(c, a); }
};

template <>
class cast_ast<func_decl> {
public:
    func_decl operator()(context& c, Helix_ast a) const { return to_func_decl(c, a); }
};

template <typename T>
class ast_vector_tpl : public object {
    Helix_ast_vector v_ = nullptr;
    void init(Helix_ast_vector v) {
        v_ = v;
        if (v_) Helix_ast_vector_inc_ref(ctx(), v_);
    }
public:
    ast_vector_tpl() = default;
    explicit ast_vector_tpl(context& c) : object(c) { init(Helix_mk_ast_vector(c)); }
    ast_vector_tpl(context& c, Helix_ast_vector v) : object(c) { init(v); }
    ast_vector_tpl(context& c, const ast_vector_tpl& src) : object(c) {
        init(Helix_ast_vector_translate(src.ctx(), src, c));
        c.check_error();
    }
    ast_vector_tpl(const ast_vector_tpl& o) : object(o) { init(o.v_); }
    ast_vector_tpl(ast_vector_tpl&& o) noexcept : object(o), v_(o.v_) { o.v_ = nullptr; }
    ~ast_vector_tpl() override { if (v_) Helix_ast_vector_dec_ref(ctx(), v_); }

    ast_vector_tpl& operator=(const ast_vector_tpl& o) {
        if (this != &o) {
            if (o.v_) Helix_ast_vector_inc_ref(o.ctx(), o.v_);
            if (v_) Helix_ast_vector_dec_ref(ctx(), v_);
            ctx_ = o.ctx_;
            v_ = o.v_;
        }
        return *this;
    }
    ast_vector_tpl& operator=(ast_vector_tpl&& o) noexcept {
        if (this != &o) {
            if (v_) Helix_ast_vector_dec_ref(ctx(), v_);
            ctx_ = o.ctx_;
            v_ = o.v_;
            o.v_ = nullptr;
        }
        return *this;
    }

    operator Helix_ast_vector() const noexcept { return v_; }
    unsigned size() const { return v_ ? Helix_ast_vector_size(ctx(), v_) : 0; }
    bool empty() const { return size() == 0; }
    void push_back(const T& e) { check_context(*this, e); Helix_ast_vector_push(ctx(), v_, static_cast<Helix_ast>(e)); check_error(); }
    void resize(unsigned n) { Helix_ast_vector_resize(ctx(), v_, n); check_error(); }
    void clear() { resize(0); }
    void pop_back() { assert(size() > 0); resize(size() - 1); }
    bool contains(const T& x) const {
        for (unsigned i = 0; i < size(); ++i) {
            if (eq((*this)[i], x)) return true;
        }
        return false;
    }
    ast_vector_tpl& set(unsigned i, const ast& e) {
        check_context(*this, e);
        Helix_ast_vector_set(ctx(), v_, i, static_cast<Helix_ast>(e));
        check_error();
        return *this;
    }
    ast_vector_tpl translate(context& target) const {
        ast_vector_tpl r(target, Helix_ast_vector_translate(ctx(), v_, target));
        target.check_error();
        return r;
    }
    T operator[](unsigned i) const {
        Helix_ast a = Helix_ast_vector_get(ctx(), v_, i);
        check_error();
        return cast_ast<T>()(ctx(), a);
    }
    T front() const { return (*this)[0]; }
    T back() const { return (*this)[size() - 1]; }
    std::string to_string() const { return v_ ? std::string(Helix_ast_vector_to_string(ctx(), v_)) : std::string(); }

    struct iterator {
        using iterator_category = std::input_iterator_tag;
        using value_type = T;
        using difference_type = std::ptrdiff_t;
        using pointer = const T*;
        using reference = T;
        const ast_vector_tpl* vec;
        unsigned idx;
        bool operator==(const iterator& o) const noexcept { return idx == o.idx; }
        bool operator!=(const iterator& o) const noexcept { return idx != o.idx; }
        iterator& operator++() noexcept { ++idx; return *this; }
        iterator operator++(int) noexcept { iterator tmp = *this; ++idx; return tmp; }
        void set(const T& arg) {
            check_context(*vec, arg);
            Helix_ast_vector_set(vec->ctx(), *vec, idx, static_cast<Helix_ast>(arg));
            vec->check_error();
        }
        T operator*() const { return (*vec)[idx]; }
        struct arrow_proxy {
            T val;
            const T* operator->() const noexcept { return &val; }
        };
        arrow_proxy operator->() const { return {(*vec)[idx]}; }
    };
    iterator begin() const noexcept { return {this, 0}; }
    iterator end() const { return {this, size()}; }

    friend std::ostream& operator<<(std::ostream& out, const ast_vector_tpl& v) {
        return out << v.to_string();
    }
};

template <typename T>
class array {
    std::vector<T> data_;
public:
    array() = default;
    explicit array(unsigned sz) : data_(sz) {}
    array(unsigned sz, const T& val) : data_(sz, val) {}
    template <typename T2>
    explicit array(const ast_vector_tpl<T2>& v) {
        data_.reserve(v.size());
        for (unsigned i = 0; i < v.size(); ++i) data_.push_back(static_cast<T>(v[i]));
    }
    unsigned size() const noexcept { return static_cast<unsigned>(data_.size()); }
    bool empty() const noexcept { return data_.empty(); }
    void resize(unsigned sz) { data_.resize(sz); }
    void resize(unsigned sz, const T& val) { data_.resize(sz, val); }
    T& operator[](unsigned i) noexcept { return data_[i]; }
    const T& operator[](unsigned i) const noexcept { return data_[i]; }
    T* ptr() noexcept { return data_.empty() ? nullptr : data_.data(); }
    const T* ptr() const noexcept { return data_.empty() ? nullptr : data_.data(); }
    auto begin() noexcept { return data_.begin(); }
    auto end() noexcept { return data_.end(); }
    auto begin() const noexcept { return data_.begin(); }
    auto end() const noexcept { return data_.end(); }
};

class ast_map : public object {
    Helix_ast_map m_ = nullptr;
    void init(Helix_ast_map m) {
        m_ = m;
        if (m_) Helix_ast_map_inc_ref(ctx(), m_);
    }
public:
    explicit ast_map(context& c) : object(c) { init(Helix_mk_ast_map(c)); }
    ast_map(context& c, Helix_ast_map m) : object(c) { init(m); }
    ast_map(const ast_map& o) : object(o) { init(o.m_); }
    ast_map(ast_map&& o) noexcept : object(o), m_(o.m_) { o.m_ = nullptr; }
    ~ast_map() override { if (m_) Helix_ast_map_dec_ref(ctx(), m_); }
    ast_map& operator=(const ast_map& o) {
        if (this != &o) {
            if (o.m_) Helix_ast_map_inc_ref(o.ctx(), o.m_);
            if (m_) Helix_ast_map_dec_ref(ctx(), m_);
            ctx_ = o.ctx_;
            m_ = o.m_;
        }
        return *this;
    }
    ast_map& operator=(ast_map&& o) noexcept {
        if (this != &o) {
            if (m_) Helix_ast_map_dec_ref(ctx(), m_);
            ctx_ = o.ctx_;
            m_ = o.m_;
            o.m_ = nullptr;
        }
        return *this;
    }
    operator Helix_ast_map() const noexcept { return m_; }
    bool contains(const ast& k) const { check_context(*this, k); return Helix_ast_map_contains(ctx(), m_, k); }
    ast find(const ast& k) const { check_context(*this, k); ast r(ctx(), Helix_ast_map_find(ctx(), m_, k)); check_error(); return r; }
    void insert(const ast& k, const ast& v) { check_context(*this, k); check_context(*this, v); Helix_ast_map_insert(ctx(), m_, k, v); check_error(); }
    void erase(const ast& k) { check_context(*this, k); Helix_ast_map_erase(ctx(), m_, k); check_error(); }
    void reset() { Helix_ast_map_reset(ctx(), m_); check_error(); }
    unsigned size() const { return m_ ? Helix_ast_map_size(ctx(), m_) : 0; }
    bool empty() const { return size() == 0; }
    ast_vector keys() const { ast_vector r(ctx(), Helix_ast_map_keys(ctx(), m_)); check_error(); return r; }
    std::string to_string() const { return m_ ? std::string(Helix_ast_map_to_string(ctx(), m_)) : std::string(); }
    friend std::ostream& operator<<(std::ostream& out, const ast_map& m) { return out << m.to_string(); }
};

class func_entry : public object {
    Helix_func_entry e_ = nullptr;
    void init(Helix_func_entry e) {
        e_ = e;
        if (e_) Helix_func_entry_inc_ref(ctx(), e_);
    }
public:
    func_entry() = default;
    func_entry(context& c, Helix_func_entry e) : object(c) { init(e); }
    func_entry(const func_entry& o) : object(o) { init(o.e_); }
    func_entry(func_entry&& o) noexcept : object(o), e_(o.e_) { o.e_ = nullptr; }
    ~func_entry() override { if (e_) Helix_func_entry_dec_ref(ctx(), e_); }
    func_entry& operator=(const func_entry& o) {
        if (this != &o) {
            if (o.e_) Helix_func_entry_inc_ref(o.ctx(), o.e_);
            if (e_) Helix_func_entry_dec_ref(ctx(), e_);
            ctx_ = o.ctx_;
            e_ = o.e_;
        }
        return *this;
    }
    func_entry& operator=(func_entry&& o) noexcept {
        if (this != &o) {
            if (e_) Helix_func_entry_dec_ref(ctx(), e_);
            ctx_ = o.ctx_;
            e_ = o.e_;
            o.e_ = nullptr;
        }
        return *this;
    }
    operator Helix_func_entry() const noexcept { return e_; }
    explicit operator bool() const noexcept { return e_ != nullptr; }
    expr value() const { expr r(ctx(), Helix_func_entry_get_value(ctx(), e_)); check_error(); return r; }
    unsigned num_args() const { unsigned r = Helix_func_entry_get_num_args(ctx(), e_); check_error(); return r; }
    expr arg(unsigned i) const { expr r(ctx(), Helix_func_entry_get_arg(ctx(), e_, i)); check_error(); return r; }
};

class func_interp : public object {
    Helix_func_interp fi_ = nullptr;
    void init(Helix_func_interp f) {
        fi_ = f;
        if (fi_) Helix_func_interp_inc_ref(ctx(), fi_);
    }
public:
    func_interp() = default;
    func_interp(context& c, Helix_func_interp f) : object(c) { init(f); }
    func_interp(const func_interp& o) : object(o) { init(o.fi_); }
    func_interp(func_interp&& o) noexcept : object(o), fi_(o.fi_) { o.fi_ = nullptr; }
    ~func_interp() override { if (fi_) Helix_func_interp_dec_ref(ctx(), fi_); }
    func_interp& operator=(const func_interp& o) {
        if (this != &o) {
            if (o.fi_) Helix_func_interp_inc_ref(o.ctx(), o.fi_);
            if (fi_) Helix_func_interp_dec_ref(ctx(), fi_);
            ctx_ = o.ctx_;
            fi_ = o.fi_;
        }
        return *this;
    }
    func_interp& operator=(func_interp&& o) noexcept {
        if (this != &o) {
            if (fi_) Helix_func_interp_dec_ref(ctx(), fi_);
            ctx_ = o.ctx_;
            fi_ = o.fi_;
            o.fi_ = nullptr;
        }
        return *this;
    }
    operator Helix_func_interp() const noexcept { return fi_; }
    explicit operator bool() const noexcept { return fi_ != nullptr; }
    expr else_value() const { expr r(ctx(), Helix_func_interp_get_else(ctx(), fi_)); check_error(); return r; }
    unsigned num_entries() const { unsigned r = Helix_func_interp_get_num_entries(ctx(), fi_); check_error(); return r; }
    func_entry entry(unsigned i) const { func_entry e(ctx(), Helix_func_interp_get_entry(ctx(), fi_, i)); check_error(); return e; }
    void add_entry(const expr_vector& args, const expr& value) {
        check_context(*this, args);
        check_context(*this, value);
        Helix_func_interp_add_entry(ctx(), fi_, args, value);
        check_error();
    }
    void set_else(const expr& value) {
        check_context(*this, value);
        Helix_func_interp_set_else(ctx(), fi_, value);
        check_error();
    }
};

class model : public object {
    Helix_model m_ = nullptr;
    void init(Helix_model m) {
        m_ = m;
        if (m_) Helix_model_inc_ref(ctx(), m_);
    }
public:
    struct translate {};
    model() = default;
    explicit model(context& c) : object(c) { init(Helix_mk_model(c)); check_error(); }
    model(context& c, Helix_model m) : object(c) { init(m); }
    model(const model& src, context& dst, translate) : object(dst) {
        init(Helix_model_translate(src.ctx(), src, dst));
        dst.check_error();
    }
    model(const model& o) : object(o) { init(o.m_); }
    model(model&& o) noexcept : object(o), m_(o.m_) { o.m_ = nullptr; }
    ~model() override { if (m_) Helix_model_dec_ref(ctx(), m_); }
    model& operator=(const model& o) {
        if (this != &o) {
            if (o.m_) Helix_model_inc_ref(o.ctx(), o.m_);
            if (m_) Helix_model_dec_ref(ctx(), m_);
            ctx_ = o.ctx_;
            m_ = o.m_;
        }
        return *this;
    }
    model& operator=(model&& o) noexcept {
        if (this != &o) {
            if (m_) Helix_model_dec_ref(ctx(), m_);
            ctx_ = o.ctx_;
            m_ = o.m_;
            o.m_ = nullptr;
        }
        return *this;
    }
    operator Helix_model() const noexcept { return m_; }
    explicit operator bool() const noexcept { return m_ != nullptr; }

    expr eval(const expr& e, bool model_completion = true) const {
        check_context(*this, e);
        Helix_ast v = nullptr;
        bool ok = Helix_model_eval(ctx(), m_, e, model_completion, &v);
        check_error();
        if (!ok || !v) {
            if (ctx().enable_exceptions()) HELIX_THROW(exception("failed to evaluate expression in model"));
            return expr(ctx());
        }
        return expr(ctx(), v);
    }
    expr extrapolate(const expr& fml) const {
        check_context(*this, fml);
        expr r(ctx(), Helix_model_extrapolate(ctx(), m_, fml));
        check_error();
        return r;
    }
    unsigned num_consts() const { return m_ ? Helix_model_get_num_consts(ctx(), m_) : 0; }
    unsigned num_funcs() const { return m_ ? Helix_model_get_num_funcs(ctx(), m_) : 0; }
    unsigned size() const { return num_consts() + num_funcs(); }
    func_decl get_const_decl(unsigned i) const {
        func_decl f(ctx(), Helix_model_get_const_decl(ctx(), m_, i));
        check_error();
        return f;
    }
    func_decl get_func_decl(unsigned i) const {
        func_decl f(ctx(), Helix_model_get_func_decl(ctx(), m_, i));
        check_error();
        return f;
    }
    func_decl operator[](unsigned i) const {
        unsigned nc = num_consts();
        return i < nc ? get_const_decl(i) : get_func_decl(i - nc);
    }
    bool has_interp(const func_decl& f) const {
        check_context(*this, f);
        return Helix_model_has_interp(ctx(), m_, f);
    }
    expr get_const_interp(const func_decl& f) const {
        check_context(*this, f);
        Helix_ast v = Helix_model_get_const_interp(ctx(), m_, f);
        check_error();
        return expr(ctx(), v);
    }
    func_interp get_func_interp(const func_decl& f) const {
        check_context(*this, f);
        Helix_func_interp fi = Helix_model_get_func_interp(ctx(), m_, f);
        check_error();
        return func_interp(ctx(), fi);
    }
    void add_const_interp(const func_decl& f, const expr& value) {
        check_context(*this, f);
        check_context(*this, value);
        Helix_model_add_const_interp(ctx(), m_, f, value);
        check_error();
    }
    func_interp add_func_interp(const func_decl& f, const expr& else_val) {
        check_context(*this, f);
        check_context(*this, else_val);
        Helix_func_interp fi = Helix_model_add_func_interp(ctx(), m_, f, else_val);
        check_error();
        return func_interp(ctx(), fi);
    }
    unsigned num_sorts() const {
        unsigned r = m_ ? Helix_model_get_num_sorts(ctx(), m_) : 0;
        check_error();
        return r;
    }
    sort get_sort(unsigned i) const {
        sort s(ctx(), Helix_model_get_sort(ctx(), m_, i));
        check_error();
        return s;
    }
    expr_vector sort_universe(const sort& s) const {
        check_context(*this, s);
        expr_vector r(ctx(), Helix_model_get_sort_universe(ctx(), m_, s));
        check_error();
        return r;
    }
    std::string to_string() const { return m_ ? std::string(Helix_model_to_string(ctx(), m_)) : std::string(); }
    friend std::ostream& operator<<(std::ostream& out, const model& m) { return out << m.to_string(); }
};

class stats : public object {
    Helix_stats s_ = nullptr;
    void init(Helix_stats s) {
        s_ = s;
        if (s_) Helix_stats_inc_ref(ctx(), s_);
    }
public:
    stats() = default;
    stats(context& c, Helix_stats s) : object(c) { init(s); }
    stats(const stats& o) : object(o) { init(o.s_); }
    stats(stats&& o) noexcept : object(o), s_(o.s_) { o.s_ = nullptr; }
    ~stats() override { if (s_) Helix_stats_dec_ref(ctx(), s_); }
    stats& operator=(const stats& o) {
        if (this != &o) {
            if (o.s_) Helix_stats_inc_ref(o.ctx(), o.s_);
            if (s_) Helix_stats_dec_ref(ctx(), s_);
            ctx_ = o.ctx_;
            s_ = o.s_;
        }
        return *this;
    }
    stats& operator=(stats&& o) noexcept {
        if (this != &o) {
            if (s_) Helix_stats_dec_ref(ctx(), s_);
            ctx_ = o.ctx_;
            s_ = o.s_;
            o.s_ = nullptr;
        }
        return *this;
    }
    operator Helix_stats() const noexcept { return s_; }
    unsigned size() const { return s_ ? Helix_stats_size(ctx(), s_) : 0; }
    std::string key(unsigned i) const { std::string r = Helix_stats_get_key(ctx(), s_, i); check_error(); return r; }
    bool is_uint(unsigned i) const { return Helix_stats_is_uint(ctx(), s_, i); }
    bool is_double(unsigned i) const { return Helix_stats_is_double(ctx(), s_, i); }
    unsigned uint_value(unsigned i) const { unsigned v = Helix_stats_get_uint_value(ctx(), s_, i); check_error(); return v; }
    double double_value(unsigned i) const { double v = Helix_stats_get_double_value(ctx(), s_, i); check_error(); return v; }
    std::string to_string() const { return s_ ? std::string(Helix_stats_to_string(ctx(), s_)) : std::string(); }
    friend std::ostream& operator<<(std::ostream& out, const stats& s) { return out << s.to_string(); }
};

class parameter {
    Helix_parameter_kind kind_;
    func_decl decl_;
    unsigned idx_;
    context& ctx() const noexcept { return decl_.ctx(); }
    void check_error() const { ctx().check_error(); }
public:
    parameter(const func_decl& d, unsigned idx) : kind_(HELIX_PARAMETER_SYMBOL), decl_(d), idx_(idx) {
        if (idx >= d.num_parameters() && ctx().enable_exceptions()) {
            HELIX_THROW(exception("parameter index is out of bounds"));
        }
        kind_ = Helix_get_decl_parameter_kind(ctx(), d, idx);
        check_error();
    }
    parameter(const expr& e, unsigned idx) : parameter(e.decl(), idx) {}
    Helix_parameter_kind kind() const noexcept { return kind_; }
    int get_int() const { int r = Helix_get_decl_int_parameter(ctx(), decl_, idx_); check_error(); return r; }
    double get_double() const { double r = Helix_get_decl_double_parameter(ctx(), decl_, idx_); check_error(); return r; }
    std::string get_rational() const { const char* r = Helix_get_decl_rational_parameter(ctx(), decl_, idx_); check_error(); return r ? r : ""; }
    symbol get_symbol() const { symbol r(ctx(), Helix_get_decl_symbol_parameter(ctx(), decl_, idx_)); check_error(); return r; }
    sort get_sort() const { sort r(ctx(), Helix_get_decl_sort_parameter(ctx(), decl_, idx_)); check_error(); return r; }
    expr get_expr() const { expr r(ctx(), Helix_get_decl_ast_parameter(ctx(), decl_, idx_)); check_error(); return r; }
    func_decl get_decl() const { func_decl r(ctx(), Helix_get_decl_func_decl_parameter(ctx(), decl_, idx_)); check_error(); return r; }
};

inline parameter func_decl::operator[](unsigned i) const { return parameter(*this, i); }

class solver : public object {
    Helix_solver s_ = nullptr;
    void init(Helix_solver s) {
        s_ = s;
        if (s_) Helix_solver_inc_ref(ctx(), s_);
    }
public:
    struct simple {};
    struct translate {};
    explicit solver(context& c) : object(c) { init(Helix_mk_solver(c)); check_error(); }
    solver(context& c, simple) : object(c) { init(Helix_mk_simple_solver(c)); check_error(); }
    solver(context& c, const char* logic) : object(c) {
        init(Helix_mk_solver_for_logic(c, c.str_symbol(logic)));
        check_error();
    }
    solver(context& c, const symbol& logic) : object(c) {
        init(Helix_mk_solver_for_logic(c, logic));
        check_error();
    }
    solver(context& c, const solver& src, translate) : object(c) {
        init(Helix_solver_translate(src.ctx(), src, c));
        c.check_error();
    }
    solver(context& c, Helix_solver s) : object(c) { init(s); }
    solver(const solver& o) : object(o) { init(o.s_); }
    solver(solver&& o) noexcept : object(o), s_(o.s_) { o.s_ = nullptr; }
    ~solver() override { if (s_) Helix_solver_dec_ref(ctx(), s_); }

    solver& operator=(const solver& o) {
        if (this != &o) {
            if (o.s_) Helix_solver_inc_ref(o.ctx(), o.s_);
            if (s_) Helix_solver_dec_ref(ctx(), s_);
            ctx_ = o.ctx_;
            s_ = o.s_;
        }
        return *this;
    }
    solver& operator=(solver&& o) noexcept {
        if (this != &o) {
            if (s_) Helix_solver_dec_ref(ctx(), s_);
            ctx_ = o.ctx_;
            s_ = o.s_;
            o.s_ = nullptr;
        }
        return *this;
    }

    operator Helix_solver() const noexcept { return s_; }
    void set(const params& p) { Helix_solver_set_params(ctx(), s_, p); check_error(); }
    void set(const char* k, bool v) { params p(ctx()); p.set(k, v); set(p); }
    void set(const char* k, unsigned v) { params p(ctx()); p.set(k, v); set(p); }
    void set(const char* k, int v) { params p(ctx()); p.set(k, v); set(p); }
    void set(const char* k, double v) { params p(ctx()); p.set(k, v); set(p); }
    void set(const char* k, const symbol& v) { params p(ctx()); p.set(k, v); set(p); }
    void set(const char* k, const char* v) { params p(ctx()); p.set(k, v); set(p); }

    void push() { Helix_solver_push(ctx(), s_); check_error(); }
    void pop(unsigned n = 1) { Helix_solver_pop(ctx(), s_, n); check_error(); }
    void reset() { Helix_solver_reset(ctx(), s_); check_error(); }
    void reset_assertions() { Helix_solver_reset_assertions(ctx(), s_); check_error(); }
    unsigned num_scopes() const { return Helix_solver_get_num_scopes(ctx(), s_); }

    void add(const expr& e) { Helix_solver_assert(ctx(), s_, e); check_error(); }
    void add(const expr& e, const expr& p) { Helix_solver_assert_and_track(ctx(), s_, e, p); check_error(); }
    void add(const expr& e, const char* p) { add(e, ctx().bool_const(p)); }
    void add(const expr_vector& es) {
        for (unsigned i = 0; i < es.size(); ++i) add(es[i]);
    }
    void add(std::initializer_list<expr> es) {
        for (const expr& e : es) add(e);
    }
    expr_vector assertions() const { expr_vector r(ctx(), Helix_solver_get_assertions(ctx(), s_)); check_error(); return r; }

    check_result check() {
        Helix_lbool r = Helix_solver_check(ctx(), s_);
        check_error();
        return to_check_result(r);
    }
    check_result check(unsigned n, const expr* assumptions) {
        std::vector<Helix_ast> raw(n);
        for (unsigned i = 0; i < n; ++i) raw[i] = assumptions[i];
        Helix_lbool r = Helix_solver_check_assumptions(ctx(), s_, n, raw.data());
        check_error();
        return to_check_result(r);
    }
    check_result check(const expr_vector& assumptions) {
        std::vector<Helix_ast> raw;
        raw.reserve(assumptions.size());
        for (unsigned i = 0; i < assumptions.size(); ++i) raw.push_back(assumptions[i]);
        Helix_lbool r = Helix_solver_check_assumptions(ctx(), s_, static_cast<unsigned>(raw.size()), raw.data());
        check_error();
        return to_check_result(r);
    }
    check_result check(std::initializer_list<expr> assumptions) {
        std::vector<Helix_ast> raw;
        raw.reserve(assumptions.size());
        for (const expr& a : assumptions) raw.push_back(a);
        Helix_lbool r = Helix_solver_check_assumptions(ctx(), s_, static_cast<unsigned>(raw.size()), raw.data());
        check_error();
        return to_check_result(r);
    }

    model get_model() const { model m(ctx(), Helix_solver_get_model(ctx(), s_)); check_error(); return m; }
    expr proof() const { expr p(ctx(), Helix_solver_get_proof(ctx(), s_)); check_error(); return p; }
    std::string proof_string() const { std::string r = Helix_solver_get_proof_string(ctx(), s_); check_error(); return r; }
    void register_on_clause(void* user_ctx, Helix_on_clause_eh eh) {
        Helix_solver_register_on_clause(ctx(), s_, user_ctx, eh);
        check_error();
    }
    expr_vector unsat_core() const { expr_vector r(ctx(), Helix_solver_get_unsat_core(ctx(), s_)); check_error(); return r; }
    expr_vector unsat_assumptions() const { expr_vector r(ctx(), Helix_solver_get_unsat_assumptions(ctx(), s_)); check_error(); return r; }
    void block_model(Helix_block_models_mode mode = HELIX_BLOCK_MODELS_VALUES) {
        Helix_solver_block_model(ctx(), s_, mode);
        check_error();
    }
    void block_model_values(const expr_vector& terms) {
        std::vector<Helix_ast> raw;
        raw.reserve(terms.size());
        for (unsigned i = 0; i < terms.size(); ++i) raw.push_back(terms[i]);
        Helix_solver_block_model_values(ctx(), s_, static_cast<unsigned>(raw.size()), raw.data());
        check_error();
    }
    std::string model_core_string(Helix_model_cores_mode mode = HELIX_MODEL_CORES_SIMPLE) const {
        std::string r = Helix_solver_get_model_core_string(ctx(), s_, mode);
        check_error();
        return r;
    }
    check_result timeout_core(expr_vector& out_core) {
        Helix_ast_vector raw_core = nullptr;
        Helix_lbool r = Helix_solver_get_timeout_core(ctx(), s_, 0, nullptr, &raw_core);
        check_error();
        if (raw_core) out_core = expr_vector(ctx(), raw_core);
        return to_check_result(r);
    }
    check_result timeout_core(const expr_vector& assumptions, expr_vector& out_core) {
        std::vector<Helix_ast> raw;
        raw.reserve(assumptions.size());
        for (unsigned i = 0; i < assumptions.size(); ++i) raw.push_back(assumptions[i]);
        Helix_ast_vector raw_core = nullptr;
        Helix_lbool r = Helix_solver_get_timeout_core(
            ctx(), s_, static_cast<unsigned>(raw.size()), raw.data(), &raw_core);
        check_error();
        if (raw_core) out_core = expr_vector(ctx(), raw_core);
        return to_check_result(r);
    }
    expr_vector interpolants(const expr_vector& partitions, const std::vector<int>& start_of_subtree) const {
        std::vector<Helix_ast> raw;
        raw.reserve(partitions.size());
        for (unsigned i = 0; i < partitions.size(); ++i) raw.push_back(partitions[i]);
        expr_vector r(ctx(), Helix_solver_get_interpolants(ctx(), s_, static_cast<unsigned>(raw.size()),
                                                          raw.data(), start_of_subtree.data()));
        check_error();
        return r;
    }
    std::string reason_unknown() const { return std::string(Helix_solver_get_reason_unknown(ctx(), s_)); }
    expr congruence_root(const expr& t) const {
        check_context(*this, t);
        expr r(ctx(), Helix_solver_congruence_root(ctx(), s_, t));
        check_error();
        return r;
    }
    expr congruence_next(const expr& t) const {
        check_context(*this, t);
        expr r(ctx(), Helix_solver_congruence_next(ctx(), s_, t));
        check_error();
        return r;
    }
    expr congruence_explain(const expr& a, const expr& b) const {
        check_context(*this, a);
        check_context(*this, b);
        expr r(ctx(), Helix_solver_congruence_explain(ctx(), s_, a, b));
        check_error();
        return r;
    }
    expr_vector units() const { expr_vector r(ctx(), Helix_solver_get_units(ctx(), s_)); check_error(); return r; }
    expr_vector non_units() const { expr_vector r(ctx(), Helix_solver_get_non_units(ctx(), s_)); check_error(); return r; }
    expr_vector trail() const { expr_vector r(ctx(), Helix_solver_get_trail(ctx(), s_)); check_error(); return r; }
    expr_vector trail(array<unsigned>& levels) const {
        expr_vector r(ctx(), Helix_solver_get_trail(ctx(), s_));
        check_error();
        unsigned sz = r.size();
        levels.resize(sz);
        Helix_solver_get_levels(ctx(), s_, r, sz, levels.ptr());
        check_error();
        return r;
    }
    stats statistics() const { stats st(ctx(), Helix_solver_get_statistics(ctx(), s_)); check_error(); return st; }
    void interrupt() { Helix_solver_interrupt(ctx(), s_); }

    void from_string(const char* str) { Helix_solver_from_string(ctx(), s_, str); check_error(); }
    void from_file(const char* file) { Helix_solver_from_file(ctx(), s_, file); check_error(); }
    std::string to_smt2(const char* status = nullptr) const {
        std::string r = Helix_solver_to_string(ctx(), s_);
        check_error();
        if (status && *status) {
            r += "(set-info :status " + std::string(status) + ")\n";
        }
        return r;
    }
    std::string dimacs(bool include_names = true) const {
        std::string r = Helix_solver_to_dimacs_string(ctx(), s_, include_names);
        check_error();
        return r;
    }
    param_descrs get_param_descrs() const {
        Helix_param_descrs r = Helix_solver_get_param_descrs(ctx(), s_);
        check_error();
        return param_descrs(ctx(), r);
    }
    check_result consequences(const expr_vector& assumptions, const expr_vector& vars, expr_vector& conseq) {
        check_context(*this, assumptions);
        check_context(*this, vars);
        check_context(*this, conseq);
        Helix_lbool r = Helix_solver_get_consequences(ctx(), s_, assumptions, vars, conseq);
        check_error();
        return to_check_result(r);
    }
    void set_initial_value(const expr& var, const expr& value) {
        check_context(*this, var);
        check_context(*this, value);
        Helix_solver_set_initial_value(ctx(), s_, var, value);
        check_error();
    }
    void set_initial_value(const expr& var, int i) {
        set_initial_value(var, ctx().num_val(i, var.get_sort()));
    }
    void set_initial_value(const expr& var, bool b) {
        set_initial_value(var, ctx().bool_val(b));
    }
    void prefer(const expr& formula) {
        check_context(*this, formula);
        Helix_solver_prefer(ctx(), s_, formula);
        check_error();
    }
    void reset_preferences() {
        Helix_solver_reset_preferences(ctx(), s_);
        check_error();
    }
    void solve_for(const expr_vector& vars, expr_vector& terms, expr_vector& guards) {
        expr_vector variables(ctx());
        for (unsigned i = 0; i < vars.size(); ++i) {
            check_context(*this, vars[i]);
            variables.push_back(vars[i]);
        }
        terms = expr_vector(ctx());
        guards = expr_vector(ctx());
        Helix_solver_solve_for(ctx(), s_, variables, terms, guards);
        check_error();
    }
    void import_model_converter(const solver& src) {
        check_context(*this, src);
        Helix_solver_import_model_converter(ctx(), src.s_, s_);
        check_error();
    }
    expr_vector cube(expr_vector& vars, unsigned cutoff = UINT_MAX) {
        check_context(*this, vars);
        expr_vector r(ctx(), Helix_solver_cube(ctx(), s_, vars, cutoff));
        check_error();
        return r;
    }

    class cube_iterator {
        solver& s_;
        unsigned& cutoff_;
        expr_vector& vars_;
        expr_vector cube_;
        bool end_;
        bool empty_;
        void inc() {
            assert(!end_ && !empty_);
            cube_ = s_.cube(vars_, cutoff_);
            cutoff_ = UINT_MAX;
            if (cube_.size() == 1 && cube_[0u].is_false()) {
                cube_ = expr_vector(s_.ctx());
                end_ = true;
            } else if (cube_.empty()) {
                empty_ = true;
            }
        }
    public:
        cube_iterator(solver& s, expr_vector& vars, unsigned& cutoff, bool end)
            : s_(s), cutoff_(cutoff), vars_(vars), cube_(s.ctx()), end_(end), empty_(false) {
            if (!end_) inc();
        }
        cube_iterator& operator++() {
            assert(!end_);
            if (empty_) end_ = true;
            else inc();
            return *this;
        }
        const expr_vector* operator->() const noexcept { return &cube_; }
        const expr_vector& operator*() const noexcept { return cube_; }
        bool operator==(const cube_iterator& o) const noexcept { return o.end_ == end_; }
        bool operator!=(const cube_iterator& o) const noexcept { return o.end_ != end_; }
    };

    class cube_generator {
        solver& s_;
        unsigned cutoff_;
        expr_vector default_vars_;
        expr_vector& vars_;
    public:
        explicit cube_generator(solver& s)
            : s_(s), cutoff_(UINT_MAX), default_vars_(s.ctx()), vars_(default_vars_) {}
        cube_generator(solver& s, expr_vector& vars)
            : s_(s), cutoff_(UINT_MAX), default_vars_(s.ctx()), vars_(vars) {}
        cube_iterator begin() { return cube_iterator(s_, vars_, cutoff_, false); }
        cube_iterator end() { return cube_iterator(s_, vars_, cutoff_, true); }
        void set_cutoff(unsigned c) noexcept { cutoff_ = c; }
    };

    cube_generator cubes() { return cube_generator(*this); }
    cube_generator cubes(expr_vector& vars) { return cube_generator(*this, vars); }

    check_result get_abduct(const char* name, const expr& goal, expr& out_abduct) {
        check_context(*this, goal);
        Helix_ast raw = nullptr;
        Helix_lbool r = Helix_solver_get_abduct(ctx(), s_, name, goal, nullptr, &raw);
        check_error();
        if (r == HELIX_L_TRUE && raw) out_abduct = expr(ctx(), raw);
        return to_check_result(r);
    }
    check_result get_abduct(const char* name, const expr& goal,
                            const sygus_grammar& g, expr& out_abduct);
    check_result get_abduct_next(expr& out_abduct) {
        Helix_ast raw = nullptr;
        Helix_lbool r = Helix_solver_get_abduct_next(ctx(), s_, &raw);
        check_error();
        if (r == HELIX_L_TRUE && raw) out_abduct = expr(ctx(), raw);
        return to_check_result(r);
    }

    friend std::ostream& operator<<(std::ostream& out, const solver& s) { return out << s.to_smt2(); }
};

class user_propagator_base {
    solver* s_ = nullptr;
    context* c_ = nullptr;
    Helix_solver_callback cb_ = nullptr;
    bool split_called_ = false;

    static void push_cb(void* ctx, Helix_solver_callback cb) {
        auto* self = static_cast<user_propagator_base*>(ctx);
        self->cb_ = cb;
        self->push();
    }
    static void pop_cb(void* ctx, Helix_solver_callback cb, unsigned num_scopes) {
        auto* self = static_cast<user_propagator_base*>(ctx);
        self->cb_ = cb;
        self->pop(num_scopes);
    }
    static void* fresh_cb(void* ctx, Helix_context new_ctx) {
        auto* self = static_cast<user_propagator_base*>(ctx);
        (void)new_ctx;
        return self;
    }
    static void fixed_cb(void* ctx, Helix_solver_callback cb, Helix_ast t, Helix_ast val) {
        auto* self = static_cast<user_propagator_base*>(ctx);
        self->cb_ = cb;
        expr et(*self->c_, t);
        expr ev(*self->c_, val);
        self->fixed(et, ev);
    }
    static void final_cb(void* ctx, Helix_solver_callback cb) {
        auto* self = static_cast<user_propagator_base*>(ctx);
        self->cb_ = cb;
        self->final();
    }
    static void eq_cb(void* ctx, Helix_solver_callback cb, Helix_ast lx, Helix_ast ly) {
        auto* self = static_cast<user_propagator_base*>(ctx);
        self->cb_ = cb;
        expr ex(*self->c_, lx);
        expr ey(*self->c_, ly);
        self->eq(ex, ey);
    }
    static void diseq_cb(void* ctx, Helix_solver_callback cb, Helix_ast lx, Helix_ast ly) {
        auto* self = static_cast<user_propagator_base*>(ctx);
        self->cb_ = cb;
        expr ex(*self->c_, lx);
        expr ey(*self->c_, ly);
        self->diseq(ex, ey);
    }
    static void created_cb(void* ctx, Helix_solver_callback cb, Helix_ast t) {
        auto* self = static_cast<user_propagator_base*>(ctx);
        self->cb_ = cb;
        expr et(*self->c_, t);
        self->created(et);
    }
    static void decide_cb(void* ctx, Helix_solver_callback cb, Helix_ast t, unsigned idx, bool phase) {
        auto* self = static_cast<user_propagator_base*>(ctx);
        self->cb_ = cb;
        self->split_called_ = false;
        expr et(*self->c_, t);
        unsigned orig_idx = idx;
        bool orig_phase = phase;
        self->decide(et, idx, phase);
        if (!self->split_called_ &&
            (static_cast<Helix_ast>(et) != t || idx != orig_idx || phase != orig_phase)) {
            self->next_split(et, idx, phase ? HELIX_L_TRUE : HELIX_L_FALSE);
        }
    }
    static bool on_binding_cb(void* ctx, Helix_solver_callback cb, Helix_ast q, Helix_ast inst) {
        auto* self = static_cast<user_propagator_base*>(ctx);
        self->cb_ = cb;
        expr eq(*self->c_, q);
        expr ei(*self->c_, inst);
        return self->on_binding(eq, ei);
    }

public:
    explicit user_propagator_base(solver* s) : s_(s), c_(&s->ctx()) {
        Helix_solver_propagate_init(*c_, *s_, this, push_cb, pop_cb, fresh_cb);
    }
    explicit user_propagator_base(context& c) : s_(nullptr), c_(&c) {}
    virtual ~user_propagator_base() = default;

    context& ctx() const noexcept { return *c_; }

    virtual void push() = 0;
    virtual void pop(unsigned num_scopes) = 0;
    virtual user_propagator_base* fresh(context&) { return this; }
    virtual void fixed(expr const&, expr const&) {}
    virtual void final() {}
    virtual void eq(expr const&, expr const&) {}
    virtual void diseq(expr const&, expr const&) {}
    virtual void created(expr const&) {}
    virtual void decide(expr&, unsigned&, bool&) {}
    virtual bool on_binding(expr const&, expr const&) { return true; }

    void register_fixed() {
        if (s_) Helix_solver_propagate_fixed(*c_, *s_, fixed_cb);
    }
    void register_final() {
        if (s_) Helix_solver_propagate_final(*c_, *s_, final_cb);
    }
    void register_eq() {
        if (s_) Helix_solver_propagate_eq(*c_, *s_, eq_cb);
    }
    void register_diseq() {
        if (s_) Helix_solver_propagate_diseq(*c_, *s_, diseq_cb);
    }
    void register_created() {
        if (s_) Helix_solver_propagate_created(*c_, *s_, created_cb);
    }
    void register_decide() {
        if (s_) Helix_solver_propagate_decide(*c_, *s_, decide_cb);
    }
    void register_on_binding() {
        if (s_) Helix_solver_propagate_on_binding(*c_, *s_, on_binding_cb);
    }

    void add(expr const& e) {
        if (cb_) Helix_solver_propagate_register_cb(*c_, cb_, e);
        else if (s_) Helix_solver_propagate_register(*c_, *s_, e);
    }

    bool propagate(expr_vector const& fixed_deps, expr const& conseq) {
        std::vector<Helix_ast> fs;
        fs.reserve(fixed_deps.size());
        for (unsigned i = 0; i < fixed_deps.size(); ++i) fs.push_back(fixed_deps[i]);
        return Helix_solver_propagate_consequence(
            *c_, cb_, static_cast<unsigned>(fs.size()), fs.data(),
            0u, nullptr, nullptr, conseq);
    }

    bool propagate(expr_vector const& fixed_deps,
                   expr_vector const& eq_lhs,
                   expr_vector const& eq_rhs,
                   expr const& conseq) {
        std::vector<Helix_ast> fs, ls, rs;
        fs.reserve(fixed_deps.size());
        for (unsigned i = 0; i < fixed_deps.size(); ++i) fs.push_back(fixed_deps[i]);
        unsigned neq = std::min(eq_lhs.size(), eq_rhs.size());
        ls.reserve(neq);
        rs.reserve(neq);
        for (unsigned i = 0; i < neq; ++i) {
            ls.push_back(eq_lhs[i]);
            rs.push_back(eq_rhs[i]);
        }
        return Helix_solver_propagate_consequence(
            *c_, cb_, static_cast<unsigned>(fs.size()), fs.data(),
            neq, ls.data(), rs.data(), conseq);
    }

    bool conflict(expr_vector const& fixed_deps) {
        return propagate(fixed_deps, c_->bool_val(false));
    }

    bool conflict(expr_vector const& fixed_deps,
                  expr_vector const& eq_lhs,
                  expr_vector const& eq_rhs) {
        return propagate(fixed_deps, eq_lhs, eq_rhs, c_->bool_val(false));
    }

    bool next_split(expr const& e, unsigned idx = 0, Helix_lbool phase = HELIX_L_UNDEF) {
        split_called_ = true;
        return Helix_solver_next_split(*c_, cb_, e, idx, phase);
    }

    func_decl declare_fun(const char* name, sort_vector const& domain, sort const& range) {
        std::vector<Helix_sort> dom;
        dom.reserve(domain.size());
        for (unsigned i = 0; i < domain.size(); ++i) dom.push_back(domain[i]);
        Helix_symbol sym = Helix_mk_string_symbol(*c_, name);
        Helix_func_decl fd = Helix_solver_propagate_declare(
            *c_, sym, static_cast<unsigned>(dom.size()), dom.data(), range);
        return func_decl(*c_, fd);
    }
};

class optimize : public object {
    Helix_optimize o_ = nullptr;
    void init(Helix_optimize o) {
        o_ = o;
        if (o_) Helix_optimize_inc_ref(ctx(), o_);
    }
public:
    struct translate_tag {};
    class handle {
        unsigned h_ = 0;
    public:
        explicit handle(unsigned h = 0) noexcept : h_(h) {}
        unsigned value() const noexcept { return h_; }
        operator unsigned() const noexcept { return h_; }
    };

    explicit optimize(context& c) : object(c) {
        init(Helix_mk_optimize(c));
        check_error();
    }
    optimize(const optimize& o) : object(o) { init(o.o_); }
    optimize(const optimize& src, translate_tag, context& dst) : object(dst) {
        init(Helix_optimize_translate(src.ctx(), src.o_, dst));
        dst.check_error();
    }
    optimize(context& c, Helix_optimize o) : object(c) { init(o); }
    ~optimize() override { if (o_) Helix_optimize_dec_ref(ctx(), o_); }
    optimize& operator=(const optimize& o) {
        if (this != &o) {
            if (o.o_) Helix_optimize_inc_ref(o.ctx(), o.o_);
            if (o_) Helix_optimize_dec_ref(ctx(), o_);
            ctx_ = o.ctx_;
            o_ = o.o_;
        }
        return *this;
    }
    operator Helix_optimize() const noexcept { return o_; }

    void set(const params& p) { Helix_optimize_set_params(ctx(), o_, p); check_error(); }
    void push() { Helix_optimize_push(ctx(), o_); check_error(); }
    void pop() { Helix_optimize_pop(ctx(), o_); check_error(); }
    void add(const expr& e) { Helix_optimize_assert(ctx(), o_, e); check_error(); }
    void add(const expr& e, const expr& p) { Helix_optimize_assert_and_track(ctx(), o_, e, p); check_error(); }
    handle add_soft(const expr& e, unsigned weight = 1) {
        std::string w = std::to_string(weight);
        handle h(Helix_optimize_assert_soft(ctx(), o_, e, w.c_str(), nullptr));
        check_error();
        return h;
    }
    handle add_soft(const expr& e, const char* weight, const char* id = nullptr) {
        Helix_symbol sym = id ? Helix_mk_string_symbol(ctx(), id) : nullptr;
        handle h(Helix_optimize_assert_soft(ctx(), o_, e, weight, sym));
        check_error();
        return h;
    }
    handle maximize(const expr& e) {
        handle h(Helix_optimize_maximize(ctx(), o_, e));
        check_error();
        return h;
    }
    handle minimize(const expr& e) {
        handle h(Helix_optimize_minimize(ctx(), o_, e));
        check_error();
        return h;
    }
    check_result check() {
        Helix_lbool r = Helix_optimize_check(ctx(), o_, 0, nullptr);
        check_error();
        return static_cast<check_result>(r);
    }
    check_result check(const expr_vector& assumptions) {
        std::vector<Helix_ast> raw;
        raw.reserve(assumptions.size());
        for (unsigned i = 0; i < assumptions.size(); ++i) raw.push_back(assumptions[i]);
        Helix_lbool r = Helix_optimize_check(ctx(), o_, static_cast<unsigned>(raw.size()), raw.data());
        check_error();
        return static_cast<check_result>(r);
    }
    model get_model() const {
        Helix_model m = Helix_optimize_get_model(ctx(), o_);
        check_error();
        return model(ctx(), m);
    }
    model get_box_model(handle h) const {
        Helix_model m = Helix_optimize_get_box_model(ctx(), o_, h);
        check_error();
        return model(ctx(), m);
    }
    model get_box_model(unsigned idx) const {
        Helix_model m = Helix_optimize_get_box_model(ctx(), o_, idx);
        check_error();
        return model(ctx(), m);
    }
    void register_on_model(model& m, void* user_ctx, Helix_model_eh eh) {
        Helix_optimize_register_model_eh(ctx(), o_, m, user_ctx, eh);
        check_error();
    }
    void clear_on_model() {
        Helix_optimize_register_model_eh(ctx(), o_, nullptr, nullptr, nullptr);
        check_error();
    }
    expr_vector unsat_core() const {
        expr_vector r(ctx(), Helix_optimize_get_unsat_core(ctx(), o_));
        check_error();
        return r;
    }
    std::string reason_unknown() const {
        std::string r = Helix_optimize_get_reason_unknown(ctx(), o_);
        check_error();
        return r;
    }
    expr lower(handle h) const { expr r(ctx(), Helix_optimize_get_lower(ctx(), o_, h)); check_error(); return r; }
    expr upper(handle h) const { expr r(ctx(), Helix_optimize_get_upper(ctx(), o_, h)); check_error(); return r; }
    expr_vector lower_values(handle h) const { expr_vector r(ctx(), Helix_optimize_get_lower_as_vector(ctx(), o_, h)); check_error(); return r; }
    expr_vector upper_values(handle h) const { expr_vector r(ctx(), Helix_optimize_get_upper_as_vector(ctx(), o_, h)); check_error(); return r; }
    expr_vector lower_as_vector(handle h) const { return lower_values(h); }
    expr_vector upper_as_vector(handle h) const { return upper_values(h); }
    expr_vector assertions() const { expr_vector r(ctx(), Helix_optimize_get_assertions(ctx(), o_)); check_error(); return r; }
    expr_vector objectives() const { expr_vector r(ctx(), Helix_optimize_get_objectives(ctx(), o_)); check_error(); return r; }
    stats statistics() const { stats r(ctx(), Helix_optimize_get_statistics(ctx(), o_)); check_error(); return r; }
    param_descrs get_param_descrs() const { param_descrs r(ctx(), Helix_optimize_get_param_descrs(ctx(), o_)); check_error(); return r; }
    std::string get_help() const { std::string r = Helix_optimize_get_help(ctx(), o_); check_error(); return r; }
    std::string help() const { return get_help(); }
    void set_initial_value(const expr& v, const expr& val) { Helix_optimize_set_initial_value(ctx(), o_, v, val); check_error(); }
    void from_string(const char* s) { Helix_optimize_from_string(ctx(), o_, s); check_error(); }
    void from_file(const char* f) { Helix_optimize_from_file(ctx(), o_, f); check_error(); }
    std::string to_string() const { std::string r = Helix_optimize_to_string(ctx(), o_); check_error(); return r; }
    optimize translate(context& target) const { return optimize(*this, translate_tag{}, target); }

    friend std::ostream& operator<<(std::ostream& out, const optimize& o) { return out << o.to_string(); }
};

class fixedpoint : public object {
    Helix_fixedpoint fp_ = nullptr;
    void init(Helix_fixedpoint fp) {
        fp_ = fp;
        if (fp_) Helix_fixedpoint_inc_ref(ctx(), fp_);
    }
public:
    explicit fixedpoint(context& c) : object(c) {
        init(Helix_mk_fixedpoint(c));
        check_error();
    }
    fixedpoint(const fixedpoint& o) : object(o) { init(o.fp_); }
    fixedpoint(context& c, Helix_fixedpoint fp) : object(c) { init(fp); }
    ~fixedpoint() override { if (fp_) Helix_fixedpoint_dec_ref(ctx(), fp_); }
    fixedpoint& operator=(const fixedpoint& o) {
        if (this != &o) {
            if (o.fp_) Helix_fixedpoint_inc_ref(o.ctx(), o.fp_);
            if (fp_) Helix_fixedpoint_dec_ref(ctx(), fp_);
            ctx_ = o.ctx_;
            fp_ = o.fp_;
        }
        return *this;
    }
    operator Helix_fixedpoint() const noexcept { return fp_; }

    void set(const params& p) { Helix_fixedpoint_set_params(ctx(), fp_, p); check_error(); }
    void push() { Helix_fixedpoint_push(ctx(), fp_); check_error(); }
    void pop() { Helix_fixedpoint_pop(ctx(), fp_); check_error(); }

    void register_relation(const func_decl& f) {
        Helix_fixedpoint_register_relation(ctx(), fp_, f);
        check_error();
    }
    void add_rule(const expr& rule, const symbol& name) {
        Helix_fixedpoint_add_rule(ctx(), fp_, rule, name);
        check_error();
    }
    void add_rule(const expr& rule, const char* name = nullptr) {
        Helix_symbol sym = name ? Helix_mk_string_symbol(ctx(), name) : nullptr;
        Helix_fixedpoint_add_rule(ctx(), fp_, rule, sym);
        check_error();
    }
    void update_rule(const expr& rule, const symbol& name) {
        Helix_fixedpoint_update_rule(ctx(), fp_, rule, name);
        check_error();
    }
    void update_rule(const expr& rule, const char* name) {
        Helix_symbol sym = name ? Helix_mk_string_symbol(ctx(), name) : nullptr;
        Helix_fixedpoint_update_rule(ctx(), fp_, rule, sym);
        check_error();
    }
    void add_fact(const func_decl& r, unsigned num_args, unsigned args[]) {
        Helix_fixedpoint_add_fact(ctx(), fp_, r, num_args, args);
        check_error();
    }
    void add_fact(const func_decl& r, const expr_vector& args) {
        std::vector<Helix_ast> raw;
        raw.reserve(args.size());
        for (unsigned i = 0; i < args.size(); ++i) raw.push_back(args[i]);
        Helix_fixedpoint_add_fact_ast(ctx(), fp_, r, static_cast<unsigned>(raw.size()), raw.data());
        check_error();
    }
    void add(const expr& axiom) {
        Helix_fixedpoint_assert(ctx(), fp_, axiom);
        check_error();
    }
    void add_cover(int level, const func_decl& pred, const expr& prop) {
        Helix_fixedpoint_add_cover(ctx(), fp_, level, pred, prop);
        check_error();
    }
    unsigned get_num_levels(const func_decl& pred) const {
        unsigned r = Helix_fixedpoint_get_num_levels(ctx(), fp_, pred);
        check_error();
        return r;
    }
    expr get_cover_delta(int level, const func_decl& pred) const {
        Helix_ast raw = Helix_fixedpoint_get_cover_delta(ctx(), fp_, level, pred);
        check_error();
        return expr(ctx(), raw);
    }
    check_result query(const expr& q) {
        Helix_lbool r = Helix_fixedpoint_query(ctx(), fp_, q);
        check_error();
        return to_check_result(r);
    }
    check_result query(const func_decl_vector& rels) {
        std::vector<Helix_func_decl> raw;
        raw.reserve(rels.size());
        for (unsigned i = 0; i < rels.size(); ++i) raw.push_back(rels[i]);
        Helix_lbool r = Helix_fixedpoint_query_relations(ctx(), fp_, static_cast<unsigned>(raw.size()), raw.data());
        check_error();
        return to_check_result(r);
    }
    expr get_answer() const {
        Helix_ast raw = Helix_fixedpoint_get_answer(ctx(), fp_);
        check_error();
        return expr(ctx(), raw);
    }
    std::string reason_unknown() const {
        std::string r = Helix_fixedpoint_get_reason_unknown(ctx(), fp_);
        check_error();
        return r;
    }
    expr_vector rules() const {
        Helix_ast_vector raw = Helix_fixedpoint_get_rules(ctx(), fp_);
        check_error();
        return expr_vector(ctx(), raw);
    }
    expr_vector assertions() const {
        Helix_ast_vector raw = Helix_fixedpoint_get_assertions(ctx(), fp_);
        check_error();
        return expr_vector(ctx(), raw);
    }
    stats statistics() const {
        Helix_stats raw = Helix_fixedpoint_get_statistics(ctx(), fp_);
        check_error();
        return stats(ctx(), raw);
    }
    param_descrs get_param_descrs() const {
        Helix_param_descrs raw = Helix_fixedpoint_get_param_descrs(ctx(), fp_);
        check_error();
        return param_descrs(ctx(), raw);
    }
    std::string get_help() const {
        std::string r = Helix_fixedpoint_get_help(ctx(), fp_);
        check_error();
        return r;
    }
    std::string help() const { return get_help(); }
    expr_vector from_string(const char* s) {
        Helix_ast_vector raw = Helix_fixedpoint_from_string(ctx(), fp_, s);
        check_error();
        return expr_vector(ctx(), raw);
    }
    expr_vector from_file(const char* f) {
        Helix_ast_vector raw = Helix_fixedpoint_from_file(ctx(), fp_, f);
        check_error();
        return expr_vector(ctx(), raw);
    }
    std::string to_string() const {
        std::string r = Helix_fixedpoint_to_string(ctx(), fp_, 0, nullptr);
        check_error();
        return r;
    }
    std::string to_string(const expr_vector& queries) const {
        std::vector<Helix_ast> raw;
        raw.reserve(queries.size());
        for (unsigned i = 0; i < queries.size(); ++i) raw.push_back(queries[i]);
        std::string r = Helix_fixedpoint_to_string(ctx(), fp_, static_cast<unsigned>(raw.size()), raw.data());
        check_error();
        return r;
    }

    friend std::ostream& operator<<(std::ostream& out, const fixedpoint& fp) { return out << fp.to_string(); }
};

enum synth_status {
    synth_unknown     = HELIX_SYNTH_UNKNOWN,
    synth_solution    = HELIX_SYNTH_SOLUTION,
    synth_no_solution = HELIX_SYNTH_NO_SOLUTION
};

inline synth_status to_synth_status(Helix_synth_status s) noexcept {
    switch (s) {
        case HELIX_SYNTH_SOLUTION:    return synth_solution;
        case HELIX_SYNTH_NO_SOLUTION: return synth_no_solution;
        default:                      return synth_unknown;
    }
}

class sygus_grammar : public object {
    Helix_sygus_grammar g_ = nullptr;
    void init(Helix_sygus_grammar g) {
        g_ = g;
        if (g_) Helix_sygus_grammar_inc_ref(ctx(), g_);
    }
public:
    explicit sygus_grammar(context& c) : object(c) {
        init(Helix_mk_sygus_grammar(c, 0, nullptr));
        check_error();
    }
    sygus_grammar(context& c, const expr_vector& bound_vars) : object(c) {
        std::vector<Helix_ast> raw;
        raw.reserve(bound_vars.size());
        for (unsigned i = 0; i < bound_vars.size(); ++i) {
            check_context(*this, bound_vars[i]);
            raw.push_back(bound_vars[i]);
        }
        init(Helix_mk_sygus_grammar(c, static_cast<unsigned>(raw.size()), raw.data()));
        check_error();
    }
    sygus_grammar(context& c, std::initializer_list<expr> bound_vars) : object(c) {
        std::vector<Helix_ast> raw;
        raw.reserve(bound_vars.size());
        for (const expr& e : bound_vars) {
            check_context(*this, e);
            raw.push_back(e);
        }
        init(Helix_mk_sygus_grammar(c, static_cast<unsigned>(raw.size()), raw.data()));
        check_error();
    }
    sygus_grammar(context& c, Helix_sygus_grammar g) : object(c) { init(g); }
    sygus_grammar(const sygus_grammar& o) : object(o) { init(o.g_); }
    sygus_grammar(sygus_grammar&& o) noexcept : object(o), g_(o.g_) { o.g_ = nullptr; }
    ~sygus_grammar() override { if (g_) Helix_sygus_grammar_dec_ref(ctx(), g_); }
    sygus_grammar& operator=(const sygus_grammar& o) {
        if (this != &o) {
            if (o.g_) Helix_sygus_grammar_inc_ref(o.ctx(), o.g_);
            if (g_) Helix_sygus_grammar_dec_ref(ctx(), g_);
            ctx_ = o.ctx_;
            g_ = o.g_;
        }
        return *this;
    }
    operator Helix_sygus_grammar() const noexcept { return g_; }

    unsigned add_nt(const expr& nt) {
        check_context(*this, nt);
        unsigned id = Helix_sygus_grammar_add_nt(ctx(), g_, nt);
        check_error();
        return id;
    }
    void add_rule(const expr& nt, const expr& rule) {
        check_context(*this, nt);
        check_context(*this, rule);
        Helix_sygus_grammar_add_rule(ctx(), g_, nt, rule);
        check_error();
    }
    void add_op_rule(const expr& nt, const char* op_name, const expr_vector& arg_nts) {
        check_context(*this, nt);
        std::vector<Helix_ast> raw;
        raw.reserve(arg_nts.size());
        for (unsigned i = 0; i < arg_nts.size(); ++i) {
            check_context(*this, arg_nts[i]);
            raw.push_back(arg_nts[i]);
        }
        Helix_sygus_grammar_add_op_rule(
            ctx(), g_, nt, op_name, static_cast<unsigned>(raw.size()), raw.data());
        check_error();
    }
    void add_op_rule(const expr& nt, const char* op_name, std::initializer_list<expr> arg_nts) {
        expr_vector ev(ctx());
        for (const expr& e : arg_nts) ev.push_back(e);
        add_op_rule(nt, op_name, ev);
    }
    void add_any_constant(const expr& nt) {
        check_context(*this, nt);
        Helix_sygus_grammar_add_any_constant(ctx(), g_, nt);
        check_error();
    }
    void add_any_variable(const expr& nt) {
        check_context(*this, nt);
        Helix_sygus_grammar_add_any_variable(ctx(), g_, nt);
        check_error();
    }
    std::string to_string() const {
        std::string r = Helix_sygus_grammar_to_string(ctx(), g_);
        check_error();
        return r;
    }
    friend std::ostream& operator<<(std::ostream& out, const sygus_grammar& g) {
        return out << g.to_string();
    }
};

inline check_result solver::get_abduct(const char* name, const expr& goal,
                                       const sygus_grammar& g, expr& out_abduct) {
    check_context(*this, goal);
    check_context(*this, g);
    Helix_ast raw = nullptr;
    Helix_lbool r = Helix_solver_get_abduct(ctx(), s_, name, goal, g, &raw);
    check_error();
    if (r == HELIX_L_TRUE && raw) out_abduct = expr(ctx(), raw);
    return to_check_result(r);
}

class sygus : public object {
    Helix_sygus sy_ = nullptr;
    void init(Helix_sygus sy) {
        sy_ = sy;
        if (sy_) Helix_sygus_inc_ref(ctx(), sy_);
    }
public:
    explicit sygus(context& c) : object(c) {
        init(Helix_mk_sygus(c));
        check_error();
    }
    sygus(context& c, const char* logic) : object(c) {
        init(Helix_mk_sygus_for_logic(c, logic));
        check_error();
    }
    sygus(context& c, Helix_sygus sy) : object(c) { init(sy); }
    sygus(const sygus& o) : object(o) { init(o.sy_); }
    sygus(sygus&& o) noexcept : object(o), sy_(o.sy_) { o.sy_ = nullptr; }
    ~sygus() override { if (sy_) Helix_sygus_dec_ref(ctx(), sy_); }
    sygus& operator=(const sygus& o) {
        if (this != &o) {
            if (o.sy_) Helix_sygus_inc_ref(o.ctx(), o.sy_);
            if (sy_) Helix_sygus_dec_ref(ctx(), sy_);
            ctx_ = o.ctx_;
            sy_ = o.sy_;
        }
        return *this;
    }
    operator Helix_sygus() const noexcept { return sy_; }

    void set(const params& p) {
        check_context(*this, p);
        Helix_sygus_set_params(ctx(), sy_, p);
        check_error();
    }
    expr declare_var(const char* name, const sort& s) {
        check_context(*this, s);
        Helix_ast raw = Helix_sygus_declare_var(ctx(), sy_, name, s);
        check_error();
        return expr(ctx(), raw);
    }
    void declare_var(const expr& var) {
        check_context(*this, var);
        Helix_sygus_declare_var_ast(ctx(), sy_, var);
        check_error();
    }
    func_decl synth_fun(const char* name, const sort_vector& param_sorts, const sort& ret_sort) {
        check_context(*this, ret_sort);
        std::vector<Helix_sort> raw;
        raw.reserve(param_sorts.size());
        for (unsigned i = 0; i < param_sorts.size(); ++i) {
            check_context(*this, param_sorts[i]);
            raw.push_back(param_sorts[i]);
        }
        Helix_func_decl fd = Helix_sygus_synth_fun(
            ctx(), sy_, name, static_cast<unsigned>(raw.size()), raw.data(), ret_sort, nullptr);
        check_error();
        return func_decl(ctx(), fd);
    }
    func_decl synth_fun(const char* name, const sort_vector& param_sorts, const sort& ret_sort,
                        const sygus_grammar& g) {
        check_context(*this, ret_sort);
        check_context(*this, g);
        std::vector<Helix_sort> raw;
        raw.reserve(param_sorts.size());
        for (unsigned i = 0; i < param_sorts.size(); ++i) {
            check_context(*this, param_sorts[i]);
            raw.push_back(param_sorts[i]);
        }
        Helix_func_decl fd = Helix_sygus_synth_fun(
            ctx(), sy_, name, static_cast<unsigned>(raw.size()), raw.data(), ret_sort, g);
        check_error();
        return func_decl(ctx(), fd);
    }
    func_decl synth_fun(const char* name, std::initializer_list<sort> param_sorts,
                        const sort& ret_sort) {
        sort_vector sv(ctx());
        for (const sort& s : param_sorts) sv.push_back(s);
        return synth_fun(name, sv, ret_sort);
    }
    func_decl synth_fun(const char* name, std::initializer_list<sort> param_sorts,
                        const sort& ret_sort, const sygus_grammar& g) {
        sort_vector sv(ctx());
        for (const sort& s : param_sorts) sv.push_back(s);
        return synth_fun(name, sv, ret_sort, g);
    }
    func_decl synth_inv(const char* name, const sort_vector& param_sorts) {
        std::vector<Helix_sort> raw;
        raw.reserve(param_sorts.size());
        for (unsigned i = 0; i < param_sorts.size(); ++i) {
            check_context(*this, param_sorts[i]);
            raw.push_back(param_sorts[i]);
        }
        Helix_func_decl fd = Helix_sygus_synth_inv(
            ctx(), sy_, name, static_cast<unsigned>(raw.size()), raw.data(), nullptr);
        check_error();
        return func_decl(ctx(), fd);
    }
    func_decl synth_inv(const char* name, const sort_vector& param_sorts, const sygus_grammar& g) {
        check_context(*this, g);
        std::vector<Helix_sort> raw;
        raw.reserve(param_sorts.size());
        for (unsigned i = 0; i < param_sorts.size(); ++i) {
            check_context(*this, param_sorts[i]);
            raw.push_back(param_sorts[i]);
        }
        Helix_func_decl fd = Helix_sygus_synth_inv(
            ctx(), sy_, name, static_cast<unsigned>(raw.size()), raw.data(), g);
        check_error();
        return func_decl(ctx(), fd);
    }
    func_decl synth_inv(const char* name, std::initializer_list<sort> param_sorts) {
        sort_vector sv(ctx());
        for (const sort& s : param_sorts) sv.push_back(s);
        return synth_inv(name, sv);
    }
    func_decl synth_inv(const char* name, std::initializer_list<sort> param_sorts,
                        const sygus_grammar& g) {
        sort_vector sv(ctx());
        for (const sort& s : param_sorts) sv.push_back(s);
        return synth_inv(name, sv, g);
    }
    func_decl define_fun(const char* name, const expr_vector& formal_params,
                         const sort& ret_sort, const expr& body) {
        check_context(*this, ret_sort);
        check_context(*this, body);
        std::vector<Helix_ast> raw;
        raw.reserve(formal_params.size());
        for (unsigned i = 0; i < formal_params.size(); ++i) {
            check_context(*this, formal_params[i]);
            raw.push_back(formal_params[i]);
        }
        Helix_func_decl fd = Helix_sygus_define_fun(
            ctx(), sy_, name, static_cast<unsigned>(raw.size()), raw.data(), ret_sort, body);
        check_error();
        return func_decl(ctx(), fd);
    }
    func_decl define_fun(const char* name, std::initializer_list<expr> formal_params,
                         const sort& ret_sort, const expr& body) {
        expr_vector ev(ctx());
        for (const expr& e : formal_params) ev.push_back(e);
        return define_fun(name, ev, ret_sort, body);
    }
    void add_constraint(const expr& fml) {
        check_context(*this, fml);
        Helix_sygus_add_constraint(ctx(), sy_, fml);
        check_error();
    }
    void add_assume(const expr& fml) {
        check_context(*this, fml);
        Helix_sygus_add_assume(ctx(), sy_, fml);
        check_error();
    }
    void add_inv_constraint(const func_decl& inv, const func_decl& pre,
                            const func_decl& trans, const func_decl& post) {
        check_context(*this, inv);
        check_context(*this, pre);
        check_context(*this, trans);
        check_context(*this, post);
        Helix_sygus_add_inv_constraint(ctx(), sy_, inv, pre, trans, post);
        check_error();
    }
    void push() { Helix_sygus_push(ctx(), sy_); check_error(); }
    void pop(unsigned n = 1) { Helix_sygus_pop(ctx(), sy_, n); check_error(); }
    void reset() { Helix_sygus_reset(ctx(), sy_); check_error(); }

    synth_status check_synth() {
        Helix_synth_status r = Helix_sygus_check_synth(ctx(), sy_);
        check_error();
        return to_synth_status(r);
    }
    synth_status check_synth_next() {
        Helix_synth_status r = Helix_sygus_check_synth_next(ctx(), sy_);
        check_error();
        return to_synth_status(r);
    }
    unsigned num_solutions() const {
        unsigned n = Helix_sygus_get_num_solutions(ctx(), sy_);
        check_error();
        return n;
    }
    expr solution(unsigned idx = 0) const {
        Helix_ast raw = Helix_sygus_get_solution(ctx(), sy_, idx);
        check_error();
        return expr(ctx(), raw);
    }
    std::string solution_string() const {
        std::string r = Helix_sygus_get_solution_string(ctx(), sy_);
        check_error();
        return r;
    }
};

class goal : public object {
    Helix_goal g_ = nullptr;
    void init(Helix_goal g) {
        g_ = g;
        if (g_) Helix_goal_inc_ref(ctx(), g_);
    }
public:
    struct translate {};
    explicit goal(context& c, bool models = true, bool unsat_cores = false, bool proofs = false) : object(c) {
        init(Helix_mk_goal(c, models, unsat_cores, proofs));
        check_error();
    }
    goal(context& c, Helix_goal g) : object(c) { init(g); }
    goal(context& c, const goal& src, translate) : object(c) {
        init(Helix_goal_translate(src.ctx(), src, c));
        c.check_error();
    }
    goal(const goal& o) : object(o) { init(o.g_); }
    goal(goal&& o) noexcept : object(o), g_(o.g_) { o.g_ = nullptr; }
    ~goal() override { if (g_) Helix_goal_dec_ref(ctx(), g_); }
    goal& operator=(const goal& o) {
        if (this != &o) {
            if (o.g_) Helix_goal_inc_ref(o.ctx(), o.g_);
            if (g_) Helix_goal_dec_ref(ctx(), g_);
            ctx_ = o.ctx_;
            g_ = o.g_;
        }
        return *this;
    }
    goal& operator=(goal&& o) noexcept {
        if (this != &o) {
            if (g_) Helix_goal_dec_ref(ctx(), g_);
            ctx_ = o.ctx_;
            g_ = o.g_;
            o.g_ = nullptr;
        }
        return *this;
    }
    operator Helix_goal() const noexcept { return g_; }
    void add(const expr& f) { check_context(*this, f); Helix_goal_assert(ctx(), g_, f); check_error(); }
    void add(const expr_vector& v) { check_context(*this, v); for (unsigned i = 0; i < v.size(); ++i) add(v[i]); }
    unsigned size() const { return Helix_goal_size(ctx(), g_); }
    expr operator[](unsigned i) const { expr r(ctx(), Helix_goal_formula(ctx(), g_, i)); check_error(); return r; }
    Helix_goal_prec precision() const { return Helix_goal_precision(ctx(), g_); }
    bool inconsistent() const { return Helix_goal_inconsistent(ctx(), g_); }
    unsigned depth() const { return Helix_goal_depth(ctx(), g_); }
    void reset() { Helix_goal_reset(ctx(), g_); check_error(); }
    unsigned num_exprs() const { return Helix_goal_num_exprs(ctx(), g_); }
    bool is_decided_sat() const { return Helix_goal_is_decided_sat(ctx(), g_); }
    bool is_decided_unsat() const { return Helix_goal_is_decided_unsat(ctx(), g_); }
    model convert_model(const model& m) const {
        check_context(*this, m);
        model r(ctx(), Helix_goal_convert_model(ctx(), g_, m));
        check_error();
        return r;
    }
    model convert_model() const {
        model r(ctx(), Helix_goal_convert_model(ctx(), g_, nullptr));
        check_error();
        return r;
    }
    model get_model() const {
        return convert_model();
    }
    expr as_expr() const {
        unsigned n = size();
        if (n == 0) return expr(ctx(), Helix_mk_true(ctx()));
        if (n == 1) return (*this)[0u];
        std::vector<expr> keep;
        std::vector<Helix_ast> args;
        keep.reserve(n);
        args.reserve(n);
        for (unsigned i = 0; i < n; ++i) {
            keep.push_back((*this)[i]);
            args.push_back(keep.back());
        }
        expr r(ctx(), Helix_mk_and(ctx(), n, args.data()));
        check_error();
        return r;
    }
    std::string dimacs(bool include_names = true) const {
        std::string r = Helix_goal_to_dimacs_string(ctx(), g_, include_names);
        check_error();
        return r;
    }
    std::string to_string() const { return g_ ? std::string(Helix_goal_to_string(ctx(), g_)) : std::string(); }
    friend std::ostream& operator<<(std::ostream& out, const goal& g) { return out << g.to_string(); }
};

class apply_result : public object {
    Helix_apply_result r_ = nullptr;
    void init(Helix_apply_result r) {
        r_ = r;
        if (r_) Helix_apply_result_inc_ref(ctx(), r_);
    }
public:
    apply_result(context& c, Helix_apply_result r) : object(c) { init(r); }
    apply_result(const apply_result& o) : object(o) { init(o.r_); }
    apply_result(apply_result&& o) noexcept : object(o), r_(o.r_) { o.r_ = nullptr; }
    ~apply_result() override { if (r_) Helix_apply_result_dec_ref(ctx(), r_); }
    apply_result& operator=(const apply_result& o) {
        if (this != &o) {
            if (o.r_) Helix_apply_result_inc_ref(o.ctx(), o.r_);
            if (r_) Helix_apply_result_dec_ref(ctx(), r_);
            ctx_ = o.ctx_;
            r_ = o.r_;
        }
        return *this;
    }
    apply_result& operator=(apply_result&& o) noexcept {
        if (this != &o) {
            if (r_) Helix_apply_result_dec_ref(ctx(), r_);
            ctx_ = o.ctx_;
            r_ = o.r_;
            o.r_ = nullptr;
        }
        return *this;
    }
    operator Helix_apply_result() const noexcept { return r_; }
    unsigned size() const { return Helix_apply_result_get_num_subgoals(ctx(), r_); }
    goal operator[](unsigned i) const { goal g(ctx(), Helix_apply_result_get_subgoal(ctx(), r_, i)); check_error(); return g; }
    std::string to_string() const { return r_ ? std::string(Helix_apply_result_to_string(ctx(), r_)) : std::string(); }
    friend std::ostream& operator<<(std::ostream& out, const apply_result& r) { return out << r.to_string(); }
};

class probe : public object {
    Helix_probe p_ = nullptr;
    void init(Helix_probe p) {
        p_ = p;
        if (p_) Helix_probe_inc_ref(ctx(), p_);
    }
public:
    probe(context& c, const char* name) : object(c) {
        Helix_probe p = Helix_mk_probe(c, name);
        check_error();
        init(p);
    }
    probe(context& c, double val) : object(c) {
        Helix_probe p = Helix_probe_const(c, val);
        check_error();
        init(p);
    }
    probe(context& c, Helix_probe p) : object(c) { init(p); }
    probe(const probe& o) : object(o) { init(o.p_); }
    probe(probe&& o) noexcept : object(o), p_(o.p_) { o.p_ = nullptr; }
    ~probe() override { if (p_) Helix_probe_dec_ref(ctx(), p_); }
    probe& operator=(const probe& o) {
        if (this != &o) {
            if (o.p_) Helix_probe_inc_ref(o.ctx(), o.p_);
            if (p_) Helix_probe_dec_ref(ctx(), p_);
            ctx_ = o.ctx_;
            p_ = o.p_;
        }
        return *this;
    }
    probe& operator=(probe&& o) noexcept {
        if (this != &o) {
            if (p_) Helix_probe_dec_ref(ctx(), p_);
            ctx_ = o.ctx_;
            p_ = o.p_;
            o.p_ = nullptr;
        }
        return *this;
    }
    operator Helix_probe() const noexcept { return p_; }
    double apply(const goal& g) const {
        check_context(*this, g);
        double r = Helix_probe_apply(ctx(), p_, g);
        check_error();
        return r;
    }
    double operator()(const goal& g) const { return apply(g); }
};

inline probe operator<=(const probe& p1, const probe& p2) { check_context(p1, p2); probe r(p1.ctx(), Helix_probe_le(p1.ctx(), p1, p2)); p1.check_error(); return r; }
inline probe operator<=(const probe& p1, double p2) { return p1 <= probe(p1.ctx(), p2); }
inline probe operator<=(double p1, const probe& p2) { return probe(p2.ctx(), p1) <= p2; }
inline probe operator>=(const probe& p1, const probe& p2) { check_context(p1, p2); probe r(p1.ctx(), Helix_probe_ge(p1.ctx(), p1, p2)); p1.check_error(); return r; }
inline probe operator>=(const probe& p1, double p2) { return p1 >= probe(p1.ctx(), p2); }
inline probe operator>=(double p1, const probe& p2) { return probe(p2.ctx(), p1) >= p2; }
inline probe operator<(const probe& p1, const probe& p2) { check_context(p1, p2); probe r(p1.ctx(), Helix_probe_lt(p1.ctx(), p1, p2)); p1.check_error(); return r; }
inline probe operator<(const probe& p1, double p2) { return p1 < probe(p1.ctx(), p2); }
inline probe operator<(double p1, const probe& p2) { return probe(p2.ctx(), p1) < p2; }
inline probe operator>(const probe& p1, const probe& p2) { check_context(p1, p2); probe r(p1.ctx(), Helix_probe_gt(p1.ctx(), p1, p2)); p1.check_error(); return r; }
inline probe operator>(const probe& p1, double p2) { return p1 > probe(p1.ctx(), p2); }
inline probe operator>(double p1, const probe& p2) { return probe(p2.ctx(), p1) > p2; }
inline probe operator==(const probe& p1, const probe& p2) { check_context(p1, p2); probe r(p1.ctx(), Helix_probe_eq(p1.ctx(), p1, p2)); p1.check_error(); return r; }
inline probe operator==(const probe& p1, double p2) { return p1 == probe(p1.ctx(), p2); }
inline probe operator==(double p1, const probe& p2) { return probe(p2.ctx(), p1) == p2; }
inline probe operator&&(const probe& p1, const probe& p2) { check_context(p1, p2); probe r(p1.ctx(), Helix_probe_and(p1.ctx(), p1, p2)); p1.check_error(); return r; }
inline probe operator||(const probe& p1, const probe& p2) { check_context(p1, p2); probe r(p1.ctx(), Helix_probe_or(p1.ctx(), p1, p2)); p1.check_error(); return r; }
inline probe operator!(const probe& p) { probe r(p.ctx(), Helix_probe_not(p.ctx(), p)); p.check_error(); return r; }

class tactic : public object {
    Helix_tactic t_ = nullptr;
    void init(Helix_tactic t) {
        t_ = t;
        if (t_) Helix_tactic_inc_ref(ctx(), t_);
    }
public:
    tactic(context& c, const char* name) : object(c) {
        Helix_tactic t = Helix_mk_tactic(c, name);
        check_error();
        init(t);
    }
    tactic(context& c, Helix_tactic t) : object(c) { init(t); }
    tactic(const tactic& o) : object(o) { init(o.t_); }
    tactic(tactic&& o) noexcept : object(o), t_(o.t_) { o.t_ = nullptr; }
    ~tactic() override { if (t_) Helix_tactic_dec_ref(ctx(), t_); }
    tactic& operator=(const tactic& o) {
        if (this != &o) {
            if (o.t_) Helix_tactic_inc_ref(o.ctx(), o.t_);
            if (t_) Helix_tactic_dec_ref(ctx(), t_);
            ctx_ = o.ctx_;
            t_ = o.t_;
        }
        return *this;
    }
    tactic& operator=(tactic&& o) noexcept {
        if (this != &o) {
            if (t_) Helix_tactic_dec_ref(ctx(), t_);
            ctx_ = o.ctx_;
            t_ = o.t_;
            o.t_ = nullptr;
        }
        return *this;
    }
    operator Helix_tactic() const noexcept { return t_; }
    solver mk_solver() const { solver s(ctx(), Helix_mk_solver_from_tactic(ctx(), t_)); check_error(); return s; }
    apply_result apply(const goal& g) const {
        check_context(*this, g);
        apply_result r(ctx(), Helix_tactic_apply(ctx(), t_, g));
        check_error();
        return r;
    }
    apply_result operator()(const goal& g) const { return apply(g); }
    std::string help() const { const char* r = Helix_tactic_get_help(ctx(), t_); check_error(); return r ? r : ""; }
    param_descrs get_param_descrs() const {
        Helix_param_descrs r = Helix_tactic_get_param_descrs(ctx(), t_);
        check_error();
        return param_descrs(ctx(), r);
    }
};

inline tactic operator|(const tactic& t1, const tactic& t2) { check_context(t1, t2); tactic r(t1.ctx(), Helix_tactic_or_else(t1.ctx(), t1, t2)); t1.check_error(); return r; }
inline tactic with(const tactic& t, const params& p) { check_context(t, p); tactic r(t.ctx(), Helix_tactic_using_params(t.ctx(), t, p)); t.check_error(); return r; }
inline tactic try_for(const tactic& t, unsigned ms) { tactic r(t.ctx(), Helix_tactic_try_for(t.ctx(), t, ms)); t.check_error(); return r; }
inline tactic par_or(unsigned n, const tactic* tactics) {
    if (n == 0 || !tactics) HELIX_THROW(exception("a non-zero number of tactics need to be passed to par_or"));
    std::vector<Helix_tactic> buf(n);
    for (unsigned i = 0; i < n; ++i) buf[i] = tactics[i];
    tactic r(tactics[0].ctx(), Helix_tactic_par_or(tactics[0].ctx(), n, buf.data()));
    tactics[0].check_error();
    return r;
}
inline tactic fail_if(const probe& p) { tactic r(p.ctx(), Helix_tactic_fail_if(p.ctx(), p)); p.check_error(); return r; }
inline tactic when(const probe& p, const tactic& t) { check_context(p, t); tactic r(t.ctx(), Helix_tactic_when(t.ctx(), p, t)); t.check_error(); return r; }
inline tactic cond(const probe& p, const tactic& t1, const tactic& t2) { check_context(p, t1); check_context(p, t2); tactic r(t1.ctx(), Helix_tactic_cond(t1.ctx(), p, t1, t2)); t1.check_error(); return r; }

// =========================================================================
// Internal literal-promotion helper for symmetric operator overloads
// =========================================================================

namespace detail {

template <typename T>
inline expr to_num_expr(const expr& proto, T v) {
    if constexpr (std::is_signed_v<T>) {
        return proto.ctx().num_val(static_cast<int64_t>(v), proto.get_sort());
    } else {
        return proto.ctx().num_val(static_cast<uint64_t>(v), proto.get_sort());
    }
}

template <typename T>
inline expr to_domain_expr(context& c, const sort& dom, T v) {
    if constexpr (std::is_same_v<T, bool>) {
        return c.bool_val(v);
    } else if constexpr (std::is_signed_v<T>) {
        return c.num_val(static_cast<int64_t>(v), dom);
    } else {
        return c.num_val(static_cast<uint64_t>(v), dom);
    }
}

} // namespace detail

// =========================================================================
// Boolean, equality & ITE operators (mirrors z3++.h)
// =========================================================================

inline expr operator!(const expr& a) {
    Helix_ast r = Helix_mk_not(a.ctx(), a);
    a.check_error();
    return expr(a.ctx(), r);
}

inline expr operator&&(const expr& a, const expr& b) {
    check_context(a, b);
    Helix_ast args[2] = {a, b};
    Helix_ast r = Helix_mk_and(a.ctx(), 2, args);
    a.check_error();
    return expr(a.ctx(), r);
}
inline expr operator&&(const expr& a, bool b) { return a && a.ctx().bool_val(b); }
inline expr operator&&(bool a, const expr& b) { return b.ctx().bool_val(a) && b; }

inline expr operator||(const expr& a, const expr& b) {
    check_context(a, b);
    Helix_ast args[2] = {a, b};
    Helix_ast r = Helix_mk_or(a.ctx(), 2, args);
    a.check_error();
    return expr(a.ctx(), r);
}
inline expr operator||(const expr& a, bool b) { return a || a.ctx().bool_val(b); }
inline expr operator||(bool a, const expr& b) { return b.ctx().bool_val(a) || b; }

inline expr implies(const expr& a, const expr& b) {
    check_context(a, b);
    Helix_ast r = Helix_mk_implies(a.ctx(), a, b);
    a.check_error();
    return expr(a.ctx(), r);
}
inline expr implies(const expr& a, bool b) { return implies(a, a.ctx().bool_val(b)); }
inline expr implies(bool a, const expr& b) { return implies(b.ctx().bool_val(a), b); }

inline expr iff(const expr& a, const expr& b) {
    check_context(a, b);
    Helix_ast r = Helix_mk_iff(a.ctx(), a, b);
    a.check_error();
    return expr(a.ctx(), r);
}
inline expr iff(const expr& a, bool b) { return iff(a, a.ctx().bool_val(b)); }
inline expr iff(bool a, const expr& b) { return iff(b.ctx().bool_val(a), b); }

inline expr ite(const expr& c, const expr& t, const expr& e) {
    check_context(c, t);
    check_context(c, e);
    Helix_ast r = Helix_mk_ite(c.ctx(), c, t, e);
    c.check_error();
    return expr(c.ctx(), r);
}
template <typename T, std::enable_if_t<is_non_bool_integral_v<T>, int> = 0>
inline expr ite(const expr& c, const expr& t, T e) { return ite(c, t, detail::to_num_expr(t, e)); }
template <typename T, std::enable_if_t<is_non_bool_integral_v<T>, int> = 0>
inline expr ite(const expr& c, T t, const expr& e) { return ite(c, detail::to_num_expr(e, t), e); }
inline expr ite(const expr& c, const expr& t, bool e) { return ite(c, t, c.ctx().bool_val(e)); }
inline expr ite(const expr& c, bool t, const expr& e) { return ite(c, c.ctx().bool_val(t), e); }

inline expr operator==(const expr& a, const expr& b) {
    check_context(a, b);
    Helix_ast r = Helix_mk_eq(a.ctx(), a, b);
    a.check_error();
    return expr(a.ctx(), r);
}
template <typename T, std::enable_if_t<is_non_bool_integral_v<T>, int> = 0>
inline expr operator==(const expr& a, T b) { return a == detail::to_num_expr(a, b); }
template <typename T, std::enable_if_t<is_non_bool_integral_v<T>, int> = 0>
inline expr operator==(T a, const expr& b) { return detail::to_num_expr(b, a) == b; }
inline expr operator==(const expr& a, bool b) { return a == a.ctx().bool_val(b); }
inline expr operator==(bool a, const expr& b) { return b.ctx().bool_val(a) == b; }

inline expr operator!=(const expr& a, const expr& b) {
    check_context(a, b);
    Helix_ast args[2] = {a, b};
    Helix_ast r = Helix_mk_distinct(a.ctx(), 2, args);
    a.check_error();
    return expr(a.ctx(), r);
}
template <typename T, std::enable_if_t<is_non_bool_integral_v<T>, int> = 0>
inline expr operator!=(const expr& a, T b) { return a != detail::to_num_expr(a, b); }
template <typename T, std::enable_if_t<is_non_bool_integral_v<T>, int> = 0>
inline expr operator!=(T a, const expr& b) { return detail::to_num_expr(b, a) != b; }
inline expr operator!=(const expr& a, bool b) { return a != a.ctx().bool_val(b); }
inline expr operator!=(bool a, const expr& b) { return b.ctx().bool_val(a) != b; }

inline expr distinct(const expr_vector& args) {
    std::vector<Helix_ast> raw;
    raw.reserve(args.size());
    for (unsigned i = 0; i < args.size(); ++i) raw.push_back(args[i]);
    Helix_ast r = Helix_mk_distinct(args.ctx(), static_cast<unsigned>(raw.size()), raw.data());
    args.check_error();
    return expr(args.ctx(), r);
}

inline expr mk_and(const expr_vector& args) {
    std::vector<Helix_ast> raw;
    raw.reserve(args.size());
    for (unsigned i = 0; i < args.size(); ++i) raw.push_back(args[i]);
    Helix_ast r = Helix_mk_and(args.ctx(), static_cast<unsigned>(raw.size()), raw.data());
    args.check_error();
    return expr(args.ctx(), r);
}

inline expr mk_or(const expr_vector& args) {
    std::vector<Helix_ast> raw;
    raw.reserve(args.size());
    for (unsigned i = 0; i < args.size(); ++i) raw.push_back(args[i]);
    Helix_ast r = Helix_mk_or(args.ctx(), static_cast<unsigned>(raw.size()), raw.data());
    args.check_error();
    return expr(args.ctx(), r);
}

inline expr mk_xor(const expr_vector& args) {
    if (args.empty()) return args.ctx().bool_val(false);
    expr r = args[0];
    for (unsigned i = 1; i < args.size(); ++i) r = r ^ args[i];
    return r;
}

// =========================================================================
// Arithmetic & Bit-vector overloaded operators (mirrors z3++.h)
// =========================================================================

inline expr operator-(const expr& a) {
    Helix_ast r = a.is_bv()             ? Helix_mk_bvneg(a.ctx(), a)
                : a.is_finite_field()   ? Helix_mk_ff_neg(a.ctx(), a)
                                        : Helix_mk_unary_minus(a.ctx(), a);
    a.check_error();
    return expr(a.ctx(), r);
}

inline expr operator+(const expr& a, const expr& b) {
    check_context(a, b);
    Helix_ast r = nullptr;
    if (a.is_bv()) r = Helix_mk_bvadd(a.ctx(), a, b);
    else if (a.is_finite_field()) { Helix_ast args[2] = {a, b}; r = Helix_mk_ff_add(a.ctx(), 2, args); }
    else { Helix_ast args[2] = {a, b}; r = Helix_mk_add(a.ctx(), 2, args); }
    a.check_error();
    return expr(a.ctx(), r);
}
template <typename T, std::enable_if_t<is_non_bool_integral_v<T>, int> = 0>
inline expr operator+(const expr& a, T b) { return a + detail::to_num_expr(a, b); }
template <typename T, std::enable_if_t<is_non_bool_integral_v<T>, int> = 0>
inline expr operator+(T a, const expr& b) { return detail::to_num_expr(b, a) + b; }

inline expr sum(const expr_vector& args) {
    if (args.empty()) return args.ctx().int_val(0);
    if (args.size() == 1) return args[0];
    if (args[0].is_bv()) {
        expr r = args[0];
        for (unsigned i = 1; i < args.size(); ++i) r = r + args[i];
        return r;
    }
    std::vector<Helix_ast> raw;
    raw.reserve(args.size());
    for (unsigned i = 0; i < args.size(); ++i) raw.push_back(args[i]);
    Helix_ast r = args[0].is_finite_field()
                      ? Helix_mk_ff_add(args.ctx(), static_cast<unsigned>(raw.size()), raw.data())
                      : Helix_mk_add(args.ctx(), static_cast<unsigned>(raw.size()), raw.data());
    args.check_error();
    return expr(args.ctx(), r);
}

inline expr operator-(const expr& a, const expr& b) {
    check_context(a, b);
    Helix_ast r = nullptr;
    if (a.is_bv()) r = Helix_mk_bvsub(a.ctx(), a, b);
    else if (a.is_finite_field()) { Helix_ast args[2] = {a, b}; r = Helix_mk_ff_sub(a.ctx(), 2, args); }
    else { Helix_ast args[2] = {a, b}; r = Helix_mk_sub(a.ctx(), 2, args); }
    a.check_error();
    return expr(a.ctx(), r);
}
template <typename T, std::enable_if_t<is_non_bool_integral_v<T>, int> = 0>
inline expr operator-(const expr& a, T b) { return a - detail::to_num_expr(a, b); }
template <typename T, std::enable_if_t<is_non_bool_integral_v<T>, int> = 0>
inline expr operator-(T a, const expr& b) { return detail::to_num_expr(b, a) - b; }

inline expr operator*(const expr& a, const expr& b) {
    check_context(a, b);
    Helix_ast r = nullptr;
    if (a.is_bv()) r = Helix_mk_bvmul(a.ctx(), a, b);
    else if (a.is_finite_field()) { Helix_ast args[2] = {a, b}; r = Helix_mk_ff_mul(a.ctx(), 2, args); }
    else { Helix_ast args[2] = {a, b}; r = Helix_mk_mul(a.ctx(), 2, args); }
    a.check_error();
    return expr(a.ctx(), r);
}
template <typename T, std::enable_if_t<is_non_bool_integral_v<T>, int> = 0>
inline expr operator*(const expr& a, T b) { return a * detail::to_num_expr(a, b); }
template <typename T, std::enable_if_t<is_non_bool_integral_v<T>, int> = 0>
inline expr operator*(T a, const expr& b) { return detail::to_num_expr(b, a) * b; }

inline expr operator/(const expr& a, const expr& b) {
    check_context(a, b);
    Helix_ast r = a.is_bv() ? Helix_mk_bvsdiv(a.ctx(), a, b) : Helix_mk_div(a.ctx(), a, b);
    a.check_error();
    return expr(a.ctx(), r);
}
template <typename T, std::enable_if_t<is_non_bool_integral_v<T>, int> = 0>
inline expr operator/(const expr& a, T b) { return a / detail::to_num_expr(a, b); }
template <typename T, std::enable_if_t<is_non_bool_integral_v<T>, int> = 0>
inline expr operator/(T a, const expr& b) { return detail::to_num_expr(b, a) / b; }

inline expr mod(const expr& a, const expr& b) {
    check_context(a, b);
    Helix_ast r = a.is_bv() ? Helix_mk_bvsmod(a.ctx(), a, b) : Helix_mk_mod(a.ctx(), a, b);
    a.check_error();
    return expr(a.ctx(), r);
}
template <typename T, std::enable_if_t<is_non_bool_integral_v<T>, int> = 0>
inline expr mod(const expr& a, T b) { return mod(a, detail::to_num_expr(a, b)); }
template <typename T, std::enable_if_t<is_non_bool_integral_v<T>, int> = 0>
inline expr mod(T a, const expr& b) { return mod(detail::to_num_expr(b, a), b); }

inline expr operator%(const expr& a, const expr& b) { return mod(a, b); }
template <typename T, std::enable_if_t<is_non_bool_integral_v<T>, int> = 0>
inline expr operator%(const expr& a, T b) { return mod(a, b); }
template <typename T, std::enable_if_t<is_non_bool_integral_v<T>, int> = 0>
inline expr operator%(T a, const expr& b) { return mod(a, b); }

inline expr rem(const expr& a, const expr& b) {
    check_context(a, b);
    Helix_ast r = Helix_mk_rem(a.ctx(), a, b);
    a.check_error();
    return expr(a.ctx(), r);
}
template <typename T, std::enable_if_t<is_non_bool_integral_v<T>, int> = 0>
inline expr rem(const expr& a, T b) { return rem(a, detail::to_num_expr(a, b)); }
template <typename T, std::enable_if_t<is_non_bool_integral_v<T>, int> = 0>
inline expr rem(T a, const expr& b) { return rem(detail::to_num_expr(b, a), b); }

inline expr operator<(const expr& a, const expr& b) {
    check_context(a, b);
    Helix_ast r = a.is_bv() ? Helix_mk_bvslt(a.ctx(), a, b) : Helix_mk_lt(a.ctx(), a, b);
    a.check_error();
    return expr(a.ctx(), r);
}
template <typename T, std::enable_if_t<is_non_bool_integral_v<T>, int> = 0>
inline expr operator<(const expr& a, T b) { return a < detail::to_num_expr(a, b); }
template <typename T, std::enable_if_t<is_non_bool_integral_v<T>, int> = 0>
inline expr operator<(T a, const expr& b) { return detail::to_num_expr(b, a) < b; }

inline expr operator<=(const expr& a, const expr& b) {
    check_context(a, b);
    Helix_ast r = a.is_bv() ? Helix_mk_bvsle(a.ctx(), a, b) : Helix_mk_le(a.ctx(), a, b);
    a.check_error();
    return expr(a.ctx(), r);
}
template <typename T, std::enable_if_t<is_non_bool_integral_v<T>, int> = 0>
inline expr operator<=(const expr& a, T b) { return a <= detail::to_num_expr(a, b); }
template <typename T, std::enable_if_t<is_non_bool_integral_v<T>, int> = 0>
inline expr operator<=(T a, const expr& b) { return detail::to_num_expr(b, a) <= b; }

inline expr operator>(const expr& a, const expr& b) {
    check_context(a, b);
    Helix_ast r = a.is_bv() ? Helix_mk_bvsgt(a.ctx(), a, b) : Helix_mk_gt(a.ctx(), a, b);
    a.check_error();
    return expr(a.ctx(), r);
}
template <typename T, std::enable_if_t<is_non_bool_integral_v<T>, int> = 0>
inline expr operator>(const expr& a, T b) { return a > detail::to_num_expr(a, b); }
template <typename T, std::enable_if_t<is_non_bool_integral_v<T>, int> = 0>
inline expr operator>(T a, const expr& b) { return detail::to_num_expr(b, a) > b; }

inline expr operator>=(const expr& a, const expr& b) {
    check_context(a, b);
    Helix_ast r = a.is_bv() ? Helix_mk_bvsge(a.ctx(), a, b) : Helix_mk_ge(a.ctx(), a, b);
    a.check_error();
    return expr(a.ctx(), r);
}
template <typename T, std::enable_if_t<is_non_bool_integral_v<T>, int> = 0>
inline expr operator>=(const expr& a, T b) { return a >= detail::to_num_expr(a, b); }
template <typename T, std::enable_if_t<is_non_bool_integral_v<T>, int> = 0>
inline expr operator>=(T a, const expr& b) { return detail::to_num_expr(b, a) >= b; }

inline expr operator~(const expr& a) {
    Helix_ast r = Helix_mk_bvnot(a.ctx(), a);
    a.check_error();
    return expr(a.ctx(), r);
}
inline expr operator&(const expr& a, const expr& b) {
    check_context(a, b);
    if (a.is_bool()) return a && b;
    Helix_ast r = Helix_mk_bvand(a.ctx(), a, b);
    a.check_error();
    return expr(a.ctx(), r);
}
template <typename T, std::enable_if_t<is_non_bool_integral_v<T>, int> = 0>
inline expr operator&(const expr& a, T b) { return a & detail::to_num_expr(a, b); }
template <typename T, std::enable_if_t<is_non_bool_integral_v<T>, int> = 0>
inline expr operator&(T a, const expr& b) { return detail::to_num_expr(b, a) & b; }

inline expr operator|(const expr& a, const expr& b) {
    check_context(a, b);
    if (a.is_bool()) return a || b;
    Helix_ast r = Helix_mk_bvor(a.ctx(), a, b);
    a.check_error();
    return expr(a.ctx(), r);
}
template <typename T, std::enable_if_t<is_non_bool_integral_v<T>, int> = 0>
inline expr operator|(const expr& a, T b) { return a | detail::to_num_expr(a, b); }
template <typename T, std::enable_if_t<is_non_bool_integral_v<T>, int> = 0>
inline expr operator|(T a, const expr& b) { return detail::to_num_expr(b, a) | b; }

inline expr operator^(const expr& a, const expr& b) {
    check_context(a, b);
    Helix_ast r = a.is_bool() ? Helix_mk_xor(a.ctx(), a, b) : Helix_mk_bvxor(a.ctx(), a, b);
    a.check_error();
    return expr(a.ctx(), r);
}
template <typename T, std::enable_if_t<is_non_bool_integral_v<T>, int> = 0>
inline expr operator^(const expr& a, T b) { return a ^ detail::to_num_expr(a, b); }
template <typename T, std::enable_if_t<is_non_bool_integral_v<T>, int> = 0>
inline expr operator^(T a, const expr& b) { return detail::to_num_expr(b, a) ^ b; }

// =========================================================================
// Bit-vector free functions with Z3-style symmetric literal overloads
// =========================================================================

#define HELIX_DEF_BV_BINOP(NAME, CFUNC)                                                      \
    inline expr NAME(const expr& a, const expr& b) {                                         \
        check_context(a, b);                                                                 \
        expr r(a.ctx(), CFUNC(a.ctx(), a, b));                                               \
        a.check_error();                                                                     \
        return r;                                                                            \
    }                                                                                        \
    template <typename T, std::enable_if_t<is_non_bool_integral_v<T>, int> = 0>              \
    inline expr NAME(const expr& a, T b) { return NAME(a, detail::to_num_expr(a, b)); }      \
    template <typename T, std::enable_if_t<is_non_bool_integral_v<T>, int> = 0>              \
    inline expr NAME(T a, const expr& b) { return NAME(detail::to_num_expr(b, a), b); }

HELIX_DEF_BV_BINOP(udiv, Helix_mk_bvudiv)
HELIX_DEF_BV_BINOP(sdiv, Helix_mk_bvsdiv)
HELIX_DEF_BV_BINOP(urem, Helix_mk_bvurem)
HELIX_DEF_BV_BINOP(srem, Helix_mk_bvsrem)
HELIX_DEF_BV_BINOP(smod, Helix_mk_bvsmod)
HELIX_DEF_BV_BINOP(shl, Helix_mk_bvshl)
HELIX_DEF_BV_BINOP(lshr, Helix_mk_bvlshr)
HELIX_DEF_BV_BINOP(ashr, Helix_mk_bvashr)
HELIX_DEF_BV_BINOP(ult, Helix_mk_bvult)
HELIX_DEF_BV_BINOP(ule, Helix_mk_bvule)
HELIX_DEF_BV_BINOP(ugt, Helix_mk_bvugt)
HELIX_DEF_BV_BINOP(uge, Helix_mk_bvuge)
HELIX_DEF_BV_BINOP(slt, Helix_mk_bvslt)
HELIX_DEF_BV_BINOP(sle, Helix_mk_bvsle)
HELIX_DEF_BV_BINOP(sgt, Helix_mk_bvsgt)
HELIX_DEF_BV_BINOP(sge, Helix_mk_bvsge)
HELIX_DEF_BV_BINOP(bvnand, Helix_mk_bvnand)
HELIX_DEF_BV_BINOP(bvnor, Helix_mk_bvnor)
HELIX_DEF_BV_BINOP(bvxnor, Helix_mk_bvxnor)

inline expr nand(const expr& a, const expr& b) {
    check_context(a, b);
    if (a.is_bool()) return !(a && b);
    expr r(a.ctx(), Helix_mk_bvnand(a.ctx(), a, b));
    a.check_error();
    return r;
}
template <typename T, std::enable_if_t<is_non_bool_integral_v<T>, int> = 0>
inline expr nand(const expr& a, T b) { return nand(a, detail::to_num_expr(a, b)); }
template <typename T, std::enable_if_t<is_non_bool_integral_v<T>, int> = 0>
inline expr nand(T a, const expr& b) { return nand(detail::to_num_expr(b, a), b); }

inline expr nor(const expr& a, const expr& b) {
    check_context(a, b);
    if (a.is_bool()) return !(a || b);
    expr r(a.ctx(), Helix_mk_bvnor(a.ctx(), a, b));
    a.check_error();
    return r;
}
template <typename T, std::enable_if_t<is_non_bool_integral_v<T>, int> = 0>
inline expr nor(const expr& a, T b) { return nor(a, detail::to_num_expr(a, b)); }
template <typename T, std::enable_if_t<is_non_bool_integral_v<T>, int> = 0>
inline expr nor(T a, const expr& b) { return nor(detail::to_num_expr(b, a), b); }

inline expr xnor(const expr& a, const expr& b) {
    check_context(a, b);
    if (a.is_bool()) return !(a ^ b);
    expr r(a.ctx(), Helix_mk_bvxnor(a.ctx(), a, b));
    a.check_error();
    return r;
}
template <typename T, std::enable_if_t<is_non_bool_integral_v<T>, int> = 0>
inline expr xnor(const expr& a, T b) { return xnor(a, detail::to_num_expr(a, b)); }
template <typename T, std::enable_if_t<is_non_bool_integral_v<T>, int> = 0>
inline expr xnor(T a, const expr& b) { return xnor(detail::to_num_expr(b, a), b); }

#undef HELIX_DEF_BV_BINOP

inline expr concat(const expr& a, const expr& b) {
    check_context(a, b);
    expr r(a.ctx(), Helix_mk_concat(a.ctx(), a, b));
    a.check_error();
    return r;
}
inline expr concat(const expr_vector& args) {
    assert(!args.empty());
    if (args.size() == 1) return args[0];
    expr r = args[args.size() - 1];
    for (unsigned i = args.size() - 1; i > 0; ) {
        --i;
        r = concat(args[i], r);
    }
    return r;
}

inline expr zext(const expr& a, unsigned i) { expr r(a.ctx(), Helix_mk_zero_ext(a.ctx(), i, a)); a.check_error(); return r; }
inline expr sext(const expr& a, unsigned i) { expr r(a.ctx(), Helix_mk_sign_ext(a.ctx(), i, a)); a.check_error(); return r; }
inline expr repeat(const expr& a, unsigned i) { expr r(a.ctx(), Helix_mk_repeat(a.ctx(), i, a)); a.check_error(); return r; }
inline expr rotate_left(const expr& a, unsigned i) { expr r(a.ctx(), Helix_mk_rotate_left(a.ctx(), i, a)); a.check_error(); return r; }
inline expr rotate_right(const expr& a, unsigned i) { expr r(a.ctx(), Helix_mk_rotate_right(a.ctx(), i, a)); a.check_error(); return r; }
inline expr bvcomp(const expr& a, const expr& b) { check_context(a, b); expr r(a.ctx(), Helix_mk_bvcomp(a.ctx(), a, b)); a.check_error(); return r; }
inline expr bv2int(const expr& a, bool is_signed = false) { expr r(a.ctx(), Helix_mk_bv2int(a.ctx(), a, is_signed)); a.check_error(); return r; }
inline expr int2bv(unsigned n, const expr& a) { expr r(a.ctx(), Helix_mk_int2bv(a.ctx(), n, a)); a.check_error(); return r; }

// Helix-native overflow predicates (true on overflow)
inline expr bvnego(const expr& a) { expr r(a.ctx(), Helix_mk_bvnego(a.ctx(), a)); a.check_error(); return r; }
inline expr bvuaddo(const expr& a, const expr& b) { check_context(a, b); expr r(a.ctx(), Helix_mk_bvuaddo(a.ctx(), a, b)); a.check_error(); return r; }
inline expr bvsaddo(const expr& a, const expr& b) { check_context(a, b); expr r(a.ctx(), Helix_mk_bvsaddo(a.ctx(), a, b)); a.check_error(); return r; }
inline expr bvusubo(const expr& a, const expr& b) { check_context(a, b); expr r(a.ctx(), Helix_mk_bvusubo(a.ctx(), a, b)); a.check_error(); return r; }
inline expr bvssubo(const expr& a, const expr& b) { check_context(a, b); expr r(a.ctx(), Helix_mk_bvssubo(a.ctx(), a, b)); a.check_error(); return r; }
inline expr bvumulo(const expr& a, const expr& b) { check_context(a, b); expr r(a.ctx(), Helix_mk_bvumulo(a.ctx(), a, b)); a.check_error(); return r; }
inline expr bvsmulo(const expr& a, const expr& b) { check_context(a, b); expr r(a.ctx(), Helix_mk_bvsmulo(a.ctx(), a, b)); a.check_error(); return r; }
inline expr bvsdivo(const expr& a, const expr& b) { check_context(a, b); expr r(a.ctx(), Helix_mk_bvsdivo(a.ctx(), a, b)); a.check_error(); return r; }

// Z3-named no-overflow / no-underflow predicates (exact two's-complement semantics
// matching Z3's api_bv.cpp bit-for-bit across all widths w >= 1).
inline expr bvneg_no_overflow(const expr& a) { return !bvnego(a); }
inline expr bvadd_no_overflow(const expr& a, const expr& b, bool is_signed) {
    check_context(a, b);
    if (!is_signed) return !bvuaddo(a, b);
    unsigned w = a.get_sort().bv_size();
    expr zero = a.ctx().bv_val(0u, w);
    return implies(slt(zero, a) && slt(zero, b), slt(zero, a + b));
}
inline expr bvadd_no_underflow(const expr& a, const expr& b) {
    check_context(a, b);
    unsigned w = a.get_sort().bv_size();
    expr zero = a.ctx().bv_val(0u, w);
    return implies(slt(a, zero) && slt(b, zero), slt(a + b, zero));
}
inline expr bvsub_no_overflow(const expr& a, const expr& b) {
    check_context(a, b);
    unsigned w = a.get_sort().bv_size();
    expr zero = a.ctx().bv_val(0u, w);
    expr min_s = shl(a.ctx().bv_val(1u, w), a.ctx().bv_val(w - 1, w));
    return ite(b == min_s, slt(a, zero), bvadd_no_overflow(a, -b, true));
}
inline expr bvsub_no_underflow(const expr& a, const expr& b, bool is_signed) {
    check_context(a, b);
    if (!is_signed) return ule(b, a);
    unsigned w = a.get_sort().bv_size();
    expr zero = a.ctx().bv_val(0u, w);
    return implies(slt(zero, b), bvadd_no_underflow(a, -b));
}
inline expr bvmul_no_overflow(const expr& a, const expr& b, bool is_signed) {
    check_context(a, b);
    if (!is_signed) return !bvumulo(a, b);
    unsigned w = a.get_sort().bv_size();
    expr zero = a.ctx().bv_val(0u, w);
    return implies(slt(a, zero) == slt(b, zero), !bvsmulo(a, b));
}
inline expr bvmul_no_underflow(const expr& a, const expr& b) {
    check_context(a, b);
    unsigned w = a.get_sort().bv_size();
    expr zero = a.ctx().bv_val(0u, w);
    return implies(slt(a, zero) != slt(b, zero), !bvsmulo(a, b));
}
inline expr bvsdiv_no_overflow(const expr& a, const expr& b) { return !bvsdivo(a, b); }

inline expr bvredand(const expr& a) {
    unsigned w = a.get_sort().bv_size();
    return bvcomp(a, ~a.ctx().bv_val(0u, w));
}
inline expr bvredor(const expr& a) {
    unsigned w = a.get_sort().bv_size();
    return ~bvcomp(a, a.ctx().bv_val(0u, w));
}

inline expr ext_rotate_left(const expr& a, const expr& n) {
    check_context(a, n);
    unsigned w = a.get_sort().bv_size();
    expr wbv = a.ctx().bv_val(w, w);
    expr s = urem(n, wbv);
    return shl(a, s) | lshr(a, wbv - s);
}
inline expr ext_rotate_right(const expr& a, const expr& n) {
    check_context(a, n);
    unsigned w = a.get_sort().bv_size();
    expr wbv = a.ctx().bv_val(w, w);
    expr s = urem(n, wbv);
    return lshr(a, s) | shl(a, wbv - s);
}

inline expr min(const expr& a, const expr& b) {
    check_context(a, b);
    return a.is_bv() ? ite(uge(a, b), b, a) : ite(a >= b, b, a);
}
template <typename T, std::enable_if_t<is_non_bool_integral_v<T>, int> = 0>
inline expr min(const expr& a, T b) { return min(a, detail::to_num_expr(a, b)); }
template <typename T, std::enable_if_t<is_non_bool_integral_v<T>, int> = 0>
inline expr min(T a, const expr& b) { return min(detail::to_num_expr(b, a), b); }

inline expr max(const expr& a, const expr& b) {
    check_context(a, b);
    return a.is_bv() ? ite(uge(a, b), a, b) : ite(a >= b, a, b);
}
template <typename T, std::enable_if_t<is_non_bool_integral_v<T>, int> = 0>
inline expr max(const expr& a, T b) { return max(a, detail::to_num_expr(a, b)); }
template <typename T, std::enable_if_t<is_non_bool_integral_v<T>, int> = 0>
inline expr max(T a, const expr& b) { return max(detail::to_num_expr(b, a), b); }

// Pseudo-Boolean constraints lowered cleanly to LIA (exact semantics).
namespace detail {
inline expr pb_sum(const expr_vector& es, const int* coeffs) {
    context& c = es.ctx();
    expr acc = c.int_val(0);
    for (unsigned i = 0; i < es.size(); ++i) {
        int coeff = coeffs ? coeffs[i] : 1;
        expr term = ite(es[i], c.int_val(coeff), c.int_val(0));
        acc = (i == 0) ? term : (acc + term);
    }
    return acc;
}
} // namespace detail

inline expr pble(const expr_vector& es, const int* coeffs, int bound) {
    std::vector<Helix_ast> raw;
    raw.reserve(es.size());
    for (unsigned i = 0; i < es.size(); ++i) raw.push_back(es[i]);
    Helix_ast r = Helix_mk_pble(es.ctx(), static_cast<unsigned>(raw.size()), raw.data(), coeffs, bound);
    es.check_error();
    return expr(es.ctx(), r);
}
inline expr pbge(const expr_vector& es, const int* coeffs, int bound) {
    std::vector<Helix_ast> raw;
    raw.reserve(es.size());
    for (unsigned i = 0; i < es.size(); ++i) raw.push_back(es[i]);
    Helix_ast r = Helix_mk_pbge(es.ctx(), static_cast<unsigned>(raw.size()), raw.data(), coeffs, bound);
    es.check_error();
    return expr(es.ctx(), r);
}
inline expr pbeq(const expr_vector& es, const int* coeffs, int bound) {
    std::vector<Helix_ast> raw;
    raw.reserve(es.size());
    for (unsigned i = 0; i < es.size(); ++i) raw.push_back(es[i]);
    Helix_ast r = Helix_mk_pbeq(es.ctx(), static_cast<unsigned>(raw.size()), raw.data(), coeffs, bound);
    es.check_error();
    return expr(es.ctx(), r);
}
inline expr pble(const expr_vector& es, const std::vector<int>& coeffs, int bound) {
    return pble(es, coeffs.data(), bound);
}
inline expr pbge(const expr_vector& es, const std::vector<int>& coeffs, int bound) {
    return pbge(es, coeffs.data(), bound);
}
inline expr pbeq(const expr_vector& es, const std::vector<int>& coeffs, int bound) {
    return pbeq(es, coeffs.data(), bound);
}
inline expr atmost(const expr_vector& es, unsigned bound) {
    std::vector<Helix_ast> raw;
    raw.reserve(es.size());
    for (unsigned i = 0; i < es.size(); ++i) raw.push_back(es[i]);
    Helix_ast r = Helix_mk_atmost(es.ctx(), static_cast<unsigned>(raw.size()), raw.data(), bound);
    es.check_error();
    return expr(es.ctx(), r);
}
inline expr atleast(const expr_vector& es, unsigned bound) {
    std::vector<Helix_ast> raw;
    raw.reserve(es.size());
    for (unsigned i = 0; i < es.size(); ++i) raw.push_back(es[i]);
    Helix_ast r = Helix_mk_atleast(es.ctx(), static_cast<unsigned>(raw.size()), raw.data(), bound);
    es.check_error();
    return expr(es.ctx(), r);
}

// Finite-field helpers
inline expr ff_neg(const expr& a) {
    expr r(a.ctx(), Helix_mk_ff_neg(a.ctx(), a));
    a.check_error();
    return r;
}
inline expr ff_add(const expr& a, const expr& b) {
    check_context(a, b);
    Helix_ast args[2] = {a, b};
    expr r(a.ctx(), Helix_mk_ff_add(a.ctx(), 2, args));
    a.check_error();
    return r;
}
inline expr ff_add(const expr_vector& args) {
    std::vector<Helix_ast> raw;
    raw.reserve(args.size());
    for (unsigned i = 0; i < args.size(); ++i) raw.push_back(args[i]);
    expr r(args.ctx(), Helix_mk_ff_add(args.ctx(), static_cast<unsigned>(raw.size()),
                                       raw.empty() ? nullptr : raw.data()));
    args.check_error();
    return r;
}
inline expr ff_sub(const expr& a, const expr& b) {
    check_context(a, b);
    Helix_ast args[2] = {a, b};
    expr r(a.ctx(), Helix_mk_ff_sub(a.ctx(), 2, args));
    a.check_error();
    return r;
}
inline expr ff_sub(const expr_vector& args) {
    std::vector<Helix_ast> raw;
    raw.reserve(args.size());
    for (unsigned i = 0; i < args.size(); ++i) raw.push_back(args[i]);
    expr r(args.ctx(), Helix_mk_ff_sub(args.ctx(), static_cast<unsigned>(raw.size()),
                                       raw.empty() ? nullptr : raw.data()));
    args.check_error();
    return r;
}
inline expr ff_mul(const expr& a, const expr& b) {
    check_context(a, b);
    Helix_ast args[2] = {a, b};
    expr r(a.ctx(), Helix_mk_ff_mul(a.ctx(), 2, args));
    a.check_error();
    return r;
}
inline expr ff_mul(const expr_vector& args) {
    std::vector<Helix_ast> raw;
    raw.reserve(args.size());
    for (unsigned i = 0; i < args.size(); ++i) raw.push_back(args[i]);
    expr r(args.ctx(), Helix_mk_ff_mul(args.ctx(), static_cast<unsigned>(raw.size()),
                                       raw.empty() ? nullptr : raw.data()));
    args.check_error();
    return r;
}
inline expr ff_bitsum(const expr_vector& args) {
    std::vector<Helix_ast> raw;
    raw.reserve(args.size());
    for (unsigned i = 0; i < args.size(); ++i) raw.push_back(args[i]);
    expr r(args.ctx(), Helix_mk_ff_bitsum(args.ctx(), static_cast<unsigned>(raw.size()),
                                          raw.empty() ? nullptr : raw.data()));
    args.check_error();
    return r;
}

// Arithmetic helpers
inline expr abs(const expr& a) { expr r(a.ctx(), Helix_mk_abs(a.ctx(), a)); a.check_error(); return r; }
inline expr to_real(const expr& a) { expr r(a.ctx(), Helix_mk_int2real(a.ctx(), a)); a.check_error(); return r; }
inline expr to_int(const expr& a) { expr r(a.ctx(), Helix_mk_real2int(a.ctx(), a)); a.check_error(); return r; }
inline expr is_int(const expr& a) { expr r(a.ctx(), Helix_mk_is_int(a.ctx(), a)); a.check_error(); return r; }
inline expr divisible(const expr& a, unsigned k) { expr r(a.ctx(), Helix_mk_divisible(a.ctx(), a, k)); a.check_error(); return r; }
inline expr pw(const expr& a, const expr& b) {
    check_context(a, b);
    expr r(a.ctx(), Helix_mk_power(a.ctx(), a, b));
    a.check_error();
    return r;
}
inline expr pw(const expr& a, int b) { return pw(a, a.ctx().num_val(b, a.get_sort())); }
inline expr pw(int a, const expr& b) { return pw(b.ctx().num_val(a, b.get_sort()), b); }

// =========================================================================
// Array helpers (mirrors z3++.h)
// =========================================================================

inline expr select(const expr& a, const expr& i) {
    check_context(a, i);
    expr r(a.ctx(), Helix_mk_select(a.ctx(), a, i));
    a.check_error();
    return r;
}
template <typename T, std::enable_if_t<is_non_bool_integral_v<T>, int> = 0>
inline expr select(const expr& a, T i) {
    return select(a, detail::to_domain_expr(a.ctx(), a.get_sort().array_domain(), i));
}

inline expr store(const expr& a, const expr& i, const expr& v) {
    check_context(a, i);
    check_context(a, v);
    expr r(a.ctx(), Helix_mk_store(a.ctx(), a, i, v));
    a.check_error();
    return r;
}
template <typename T, std::enable_if_t<is_non_bool_integral_v<T>, int> = 0>
inline expr store(const expr& a, T i, const expr& v) {
    return store(a, detail::to_domain_expr(a.ctx(), a.get_sort().array_domain(), i), v);
}
template <typename T, std::enable_if_t<is_non_bool_integral_v<T>, int> = 0>
inline expr store(const expr& a, const expr& i, T v) {
    return store(a, i, detail::to_domain_expr(a.ctx(), a.get_sort().array_range(), v));
}
template <typename T1, typename T2,
          std::enable_if_t<is_non_bool_integral_v<T1> && is_non_bool_integral_v<T2>, int> = 0>
inline expr store(const expr& a, T1 i, T2 v) {
    sort as = a.get_sort();
    return store(a, detail::to_domain_expr(a.ctx(), as.array_domain(), i),
                 detail::to_domain_expr(a.ctx(), as.array_range(), v));
}

inline expr const_array(const sort& dom, const expr& v) {
    check_context(dom, v);
    expr r(dom.ctx(), Helix_mk_const_array(dom.ctx(), dom, v));
    dom.check_error();
    return r;
}
inline expr array_ext(const expr& a, const expr& b) {
    check_context(a, b);
    expr r(a.ctx(), Helix_mk_array_ext(a.ctx(), a, b));
    a.check_error();
    return r;
}

inline expr as_array(const func_decl& f) {
    expr r(f.ctx(), Helix_mk_as_array(f.ctx(), f));
    f.check_error();
    return r;
}

// Array-backed set primitives matching Z3's (Array T Bool) set encoding.
inline expr empty_set(const sort& s) { expr r(s.ctx(), Helix_mk_empty_set(s.ctx(), s)); s.check_error(); return r; }
inline expr full_set(const sort& s) { expr r(s.ctx(), Helix_mk_full_set(s.ctx(), s)); s.check_error(); return r; }
inline expr set_member(const expr& elem, const expr& set) {
    check_context(elem, set);
    expr r(elem.ctx(), Helix_mk_set_member(elem.ctx(), elem, set));
    elem.check_error();
    return r;
}
inline expr set_add(const expr& set, const expr& elem) {
    check_context(set, elem);
    expr r(set.ctx(), Helix_mk_set_add(set.ctx(), set, elem));
    set.check_error();
    return r;
}
inline expr set_del(const expr& set, const expr& elem) {
    check_context(set, elem);
    expr r(set.ctx(), Helix_mk_set_del(set.ctx(), set, elem));
    set.check_error();
    return r;
}
inline expr set_union(const expr& a, const expr& b) {
    check_context(a, b);
    Helix_ast es[2] = {a, b};
    expr r(a.ctx(), Helix_mk_set_union(a.ctx(), 2, es));
    a.check_error();
    return r;
}
inline expr set_intersect(const expr& a, const expr& b) {
    check_context(a, b);
    Helix_ast es[2] = {a, b};
    expr r(a.ctx(), Helix_mk_set_intersect(a.ctx(), 2, es));
    a.check_error();
    return r;
}
inline expr set_difference(const expr& a, const expr& b) {
    check_context(a, b);
    expr r(a.ctx(), Helix_mk_set_difference(a.ctx(), a, b));
    a.check_error();
    return r;
}
inline expr set_complement(const expr& a) {
    expr r(a.ctx(), Helix_mk_set_complement(a.ctx(), a));
    a.check_error();
    return r;
}
inline expr set_subset(const expr& a, const expr& b) {
    check_context(a, b);
    expr r(a.ctx(), Helix_mk_set_subset(a.ctx(), a, b));
    a.check_error();
    return r;
}

// =========================================================================
// Algebraic datatype builders (mirrors z3++.h constructors/constructor_list)
// =========================================================================

class constructors {
    friend class constructor_list;
    context& ctx_;
    std::vector<Helix_constructor> cons_;
    std::vector<unsigned> num_fields_;
public:
    explicit constructors(context& c) : ctx_(c) {}
    constructors(const constructors&) = delete;
    constructors& operator=(const constructors&) = delete;
    ~constructors() {
        for (Helix_constructor con : cons_) Helix_del_constructor(ctx_, con);
    }

    void add(const symbol& name, const symbol& rec, unsigned n,
             const symbol* names, const sort* fields, const unsigned* sort_refs = nullptr) {
        std::vector<Helix_symbol> nms(n);
        std::vector<Helix_sort> srts(n, nullptr);
        std::vector<unsigned> refs(n, 0);
        for (unsigned i = 0; i < n; ++i) {
            nms[i] = names[i];
            if (fields) srts[i] = static_cast<Helix_sort>(fields[i]);
            if (sort_refs) refs[i] = sort_refs[i];
        }
        Helix_constructor con = Helix_mk_constructor(ctx_, name, rec, n, nms.data(),
                                                     fields ? srts.data() : nullptr, refs.data());
        ctx_.check_error();
        cons_.push_back(con);
        num_fields_.push_back(n);
    }

    Helix_constructor operator[](unsigned i) const { return cons_[i]; }
    unsigned size() const noexcept { return static_cast<unsigned>(cons_.size()); }

    void query(unsigned i, func_decl& constructor, func_decl& tester, func_decl_vector& accs) {
        Helix_func_decl c_decl = nullptr;
        Helix_func_decl t_decl = nullptr;
        std::vector<Helix_func_decl> raw_accs(num_fields_[i], nullptr);
        Helix_query_constructor(ctx_, cons_[i], num_fields_[i], &c_decl, &t_decl, raw_accs.data());
        ctx_.check_error();
        constructor = func_decl(ctx_, c_decl);
        tester = func_decl(ctx_, t_decl);
        accs.clear();
        for (unsigned j = 0; j < num_fields_[i]; ++j) accs.push_back(func_decl(ctx_, raw_accs[j]));
    }
};

class constructor_list {
    context& ctx_;
    Helix_constructor_list clist_ = nullptr;
public:
    explicit constructor_list(const constructors& cs) : ctx_(cs.ctx_) {
        std::vector<Helix_constructor> raw(cs.size());
        for (unsigned i = 0; i < cs.size(); ++i) raw[i] = cs[i];
        clist_ = Helix_mk_constructor_list(ctx_, cs.size(), raw.data());
        ctx_.check_error();
    }
    constructor_list(const constructor_list&) = delete;
    constructor_list& operator=(const constructor_list&) = delete;
    ~constructor_list() { if (clist_) Helix_del_constructor_list(ctx_, clist_); }
    operator Helix_constructor_list() const noexcept { return clist_; }
};

// =========================================================================
// Quantifiers (mirrors z3++.h)
// =========================================================================

inline expr forall(const expr_vector& xs, const expr& b, unsigned weight, const expr_vector& patterns) {
    check_context(xs, b);
    check_context(patterns, b);
    context& c = b.ctx();
    std::vector<Helix_app> raw_vars;
    raw_vars.reserve(xs.size());
    for (unsigned i = 0; i < xs.size(); ++i) raw_vars.push_back(Helix_to_app(c, xs[i]));
    c.check_error();
    std::vector<ast> pat_guards;
    std::vector<Helix_pattern> raw_pats;
    pat_guards.reserve(patterns.size());
    raw_pats.reserve(patterns.size());
    for (unsigned i = 0; i < patterns.size(); ++i) {
        Helix_ast t = patterns[i];
        Helix_pattern p = Helix_mk_pattern(c, 1, &t);
        c.check_error();
        pat_guards.emplace_back(c, Helix_pattern_to_ast(c, p));
        raw_pats.push_back(p);
    }
    expr r(c, Helix_mk_forall_const(c, weight, static_cast<unsigned>(raw_vars.size()), raw_vars.data(),
                                    static_cast<unsigned>(raw_pats.size()), raw_pats.data(), b));
    c.check_error();
    return r;
}
inline expr forall(const expr_vector& xs, const expr& b) {
    std::vector<Helix_app> raw;
    raw.reserve(xs.size());
    for (unsigned i = 0; i < xs.size(); ++i) raw.push_back(Helix_to_app(xs.ctx(), xs[i]));
    expr r(xs.ctx(), Helix_mk_forall_const(xs.ctx(), 0, static_cast<unsigned>(raw.size()), raw.data(), 0, nullptr, b));
    xs.check_error();
    return r;
}
inline expr forall(std::initializer_list<expr> xs, const expr& b) {
    context& c = b.ctx();
    std::vector<Helix_app> raw;
    raw.reserve(xs.size());
    for (const expr& x : xs) raw.push_back(Helix_to_app(c, x));
    c.check_error();
    expr r(c, Helix_mk_forall_const(c, 0, static_cast<unsigned>(raw.size()), raw.data(), 0, nullptr, b));
    c.check_error();
    return r;
}
inline expr forall(const expr& x, const expr& b) { return forall({x}, b); }
inline expr forall(const expr& x1, const expr& x2, const expr& b) { return forall({x1, x2}, b); }
inline expr forall(const expr& x1, const expr& x2, const expr& x3, const expr& b) { return forall({x1, x2, x3}, b); }
inline expr forall(const expr& x1, const expr& x2, const expr& x3, const expr& x4, const expr& b) { return forall({x1, x2, x3, x4}, b); }

inline expr exists(const expr_vector& xs, const expr& b, unsigned weight, const expr_vector& patterns) {
    check_context(xs, b);
    check_context(patterns, b);
    context& c = b.ctx();
    std::vector<Helix_app> raw_vars;
    raw_vars.reserve(xs.size());
    for (unsigned i = 0; i < xs.size(); ++i) raw_vars.push_back(Helix_to_app(c, xs[i]));
    c.check_error();
    std::vector<ast> pat_guards;
    std::vector<Helix_pattern> raw_pats;
    pat_guards.reserve(patterns.size());
    raw_pats.reserve(patterns.size());
    for (unsigned i = 0; i < patterns.size(); ++i) {
        Helix_ast t = patterns[i];
        Helix_pattern p = Helix_mk_pattern(c, 1, &t);
        c.check_error();
        pat_guards.emplace_back(c, Helix_pattern_to_ast(c, p));
        raw_pats.push_back(p);
    }
    expr r(c, Helix_mk_exists_const(c, weight, static_cast<unsigned>(raw_vars.size()), raw_vars.data(),
                                    static_cast<unsigned>(raw_pats.size()), raw_pats.data(), b));
    c.check_error();
    return r;
}
inline expr exists(const expr_vector& xs, const expr& b) {
    std::vector<Helix_app> raw;
    raw.reserve(xs.size());
    for (unsigned i = 0; i < xs.size(); ++i) raw.push_back(Helix_to_app(xs.ctx(), xs[i]));
    expr r(xs.ctx(), Helix_mk_exists_const(xs.ctx(), 0, static_cast<unsigned>(raw.size()), raw.data(), 0, nullptr, b));
    xs.check_error();
    return r;
}
inline expr exists(std::initializer_list<expr> xs, const expr& b) {
    context& c = b.ctx();
    std::vector<Helix_app> raw;
    raw.reserve(xs.size());
    for (const expr& x : xs) raw.push_back(Helix_to_app(c, x));
    c.check_error();
    expr r(c, Helix_mk_exists_const(c, 0, static_cast<unsigned>(raw.size()), raw.data(), 0, nullptr, b));
    c.check_error();
    return r;
}
inline expr exists(const expr& x, const expr& b) { return exists({x}, b); }
inline expr exists(const expr& x1, const expr& x2, const expr& b) { return exists({x1, x2}, b); }
inline expr exists(const expr& x1, const expr& x2, const expr& x3, const expr& b) { return exists({x1, x2, x3}, b); }
inline expr exists(const expr& x1, const expr& x2, const expr& x3, const expr& x4, const expr& b) { return exists({x1, x2, x3, x4}, b); }

inline expr lambda(const expr_vector& xs, const expr& b) {
    check_context(xs, b);
    context& c = b.ctx();
    std::vector<Helix_app> raw;
    raw.reserve(xs.size());
    for (unsigned i = 0; i < xs.size(); ++i) raw.push_back(Helix_to_app(c, xs[i]));
    c.check_error();
    expr r(c, Helix_mk_lambda_const(c, static_cast<unsigned>(raw.size()), raw.data(), b));
    c.check_error();
    return r;
}
inline expr lambda(std::initializer_list<expr> xs, const expr& b) {
    context& c = b.ctx();
    std::vector<Helix_app> raw;
    raw.reserve(xs.size());
    for (const expr& x : xs) raw.push_back(Helix_to_app(c, x));
    c.check_error();
    expr r(c, Helix_mk_lambda_const(c, static_cast<unsigned>(raw.size()), raw.data(), b));
    c.check_error();
    return r;
}
inline expr lambda(const expr& x, const expr& b) { return lambda({x}, b); }
inline expr lambda(const expr& x1, const expr& x2, const expr& b) { return lambda({x1, x2}, b); }
inline expr lambda(const expr& x1, const expr& x2, const expr& x3, const expr& b) { return lambda({x1, x2, x3}, b); }
inline expr lambda(const expr& x1, const expr& x2, const expr& x3, const expr& x4, const expr& b) { return lambda({x1, x2, x3, x4}, b); }

// =========================================================================
// Deferred inline implementations
// =========================================================================

inline symbol context::str_symbol(const char* s) { return symbol(*this, Helix_mk_string_symbol(ctx_, s)); }
inline symbol context::int_symbol(int n) { return symbol(*this, Helix_mk_int_symbol(ctx_, n)); }
inline sort context::uninterpreted_sort(const char* name) { sort r(*this, Helix_mk_uninterpreted_sort(ctx_, str_symbol(name))); check_error(); return r; }
inline sort context::uninterpreted_sort(const symbol& name) { sort r(*this, Helix_mk_uninterpreted_sort(ctx_, name)); check_error(); return r; }
inline sort context::bool_sort() { return sort(*this, Helix_mk_bool_sort(ctx_)); }
inline sort context::int_sort() { return sort(*this, Helix_mk_int_sort(ctx_)); }
inline sort context::real_sort() { return sort(*this, Helix_mk_real_sort(ctx_)); }
inline sort context::bv_sort(unsigned sz) { sort r(*this, Helix_mk_bv_sort(ctx_, sz)); check_error(); return r; }
inline sort context::ff_sort(const char* size) { sort r(*this, Helix_mk_finite_field_sort(ctx_, size)); check_error(); return r; }
inline sort context::ff_sort(const std::string& size) { return ff_sort(size.c_str()); }
inline sort context::ff_sort(uint64_t size) { return ff_sort(std::to_string(size).c_str()); }
inline sort context::fpa_sort(unsigned ebits, unsigned sbits) { sort r(*this, Helix_mk_fpa_sort(ctx_, ebits, sbits)); check_error(); return r; }
template <> inline sort context::fpa_sort<16>() { sort r(*this, Helix_mk_fpa_sort_16(ctx_)); check_error(); return r; }
template <> inline sort context::fpa_sort<32>() { sort r(*this, Helix_mk_fpa_sort_32(ctx_)); check_error(); return r; }
template <> inline sort context::fpa_sort<64>() { sort r(*this, Helix_mk_fpa_sort_64(ctx_)); check_error(); return r; }
template <> inline sort context::fpa_sort<128>() { sort r(*this, Helix_mk_fpa_sort_128(ctx_)); check_error(); return r; }
inline sort context::fpa_rounding_mode() { sort r(*this, Helix_mk_fpa_rounding_mode_sort(ctx_)); check_error(); return r; }
inline sort context::array_sort(const sort& dom, const sort& rng) { sort r(*this, Helix_mk_array_sort(ctx_, dom, rng)); check_error(); return r; }
inline sort context::set_sort(const sort& s) { sort r(*this, Helix_mk_set_sort(ctx_, s)); check_error(); return r; }
inline sort context::datatype(const symbol& name, const constructors& cs) {
    std::vector<Helix_constructor> raw(cs.size());
    for (unsigned i = 0; i < cs.size(); ++i) raw[i] = cs[i];
    sort r(*this, Helix_mk_datatype(ctx_, name, cs.size(), raw.data()));
    check_error();
    return r;
}
inline sort context::datatype(const char* name, const constructors& cs) {
    return datatype(str_symbol(name), cs);
}
inline sort context::datatype_sort(const symbol& name) {
    sort r(*this, Helix_mk_uninterpreted_sort(ctx_, name));
    check_error();
    return r;
}
inline sort context::datatype_sort(const char* name) {
    return datatype_sort(str_symbol(name));
}
inline sort_vector context::datatypes(unsigned n, const symbol* names, constructor_list* const* cons) {
    sort_vector res(*this);
    std::vector<Helix_symbol> nms(n);
    std::vector<Helix_sort> srts(n, nullptr);
    std::vector<Helix_constructor_list> cls(n);
    for (unsigned i = 0; i < n; ++i) {
        nms[i] = names[i];
        cls[i] = *cons[i];
    }
    Helix_mk_datatypes(ctx_, n, nms.data(), srts.data(), cls.data());
    check_error();
    for (unsigned i = 0; i < n; ++i) res.push_back(sort(*this, srts[i]));
    return res;
}
inline expr context::variable(unsigned idx, const sort& s) {
    expr r(*this, Helix_mk_bound(ctx_, idx, s));
    check_error();
    return r;
}
inline func_decl_vector sort::constructors() const {
    assert(is_datatype());
    func_decl_vector cs(ctx());
    unsigned n = Helix_get_datatype_sort_num_constructors(ctx(), *this);
    check_error();
    for (unsigned i = 0; i < n; ++i) {
        cs.push_back(func_decl(ctx(), Helix_get_datatype_sort_constructor(ctx(), *this, i)));
        check_error();
    }
    return cs;
}
inline func_decl_vector sort::recognizers() const {
    assert(is_datatype());
    func_decl_vector rs(ctx());
    unsigned n = Helix_get_datatype_sort_num_constructors(ctx(), *this);
    check_error();
    for (unsigned i = 0; i < n; ++i) {
        rs.push_back(func_decl(ctx(), Helix_get_datatype_sort_recognizer(ctx(), *this, i)));
        check_error();
    }
    return rs;
}
inline func_decl_vector func_decl::accessors() const {
    sort s = range();
    assert(s.is_datatype());
    unsigned n = Helix_get_datatype_sort_num_constructors(ctx(), s);
    check_error();
    unsigned idx = 0;
    for (; idx < n; ++idx) {
        func_decl f(ctx(), Helix_get_datatype_sort_constructor(ctx(), s, idx));
        if (id() == f.id()) break;
    }
    assert(idx < n);
    func_decl_vector accs(ctx());
    unsigned ar = arity();
    for (unsigned i = 0; i < ar; ++i) {
        accs.push_back(func_decl(ctx(), Helix_get_datatype_sort_constructor_accessor(ctx(), s, idx, i)));
        check_error();
    }
    return accs;
}
inline sort context::tuple_sort(const char* name, unsigned n, const char* const* field_names,
                                const sort* field_sorts, func_decl& mk_decl, func_decl_vector& projs) {
    std::vector<Helix_symbol> fsyms(n);
    std::vector<Helix_sort> fsorts(n);
    std::vector<Helix_func_decl> pdecls(n);
    for (unsigned i = 0; i < n; ++i) {
        fsyms[i] = str_symbol(field_names[i]);
        fsorts[i] = field_sorts[i];
    }
    Helix_func_decl md = nullptr;
    sort r(*this, Helix_mk_tuple_sort(ctx_, str_symbol(name), n, fsyms.data(), fsorts.data(), &md, pdecls.data()));
    check_error();
    mk_decl = func_decl(*this, md);
    for (unsigned i = 0; i < n; ++i) projs.push_back(func_decl(*this, pdecls[i]));
    return r;
}
inline sort context::enumeration_sort(const char* name, unsigned n, const char* const* enum_names,
                                      func_decl_vector& cs, func_decl_vector& ts) {
    std::vector<Helix_symbol> esyms(n);
    std::vector<Helix_func_decl> cdecls(n), tdecls(n);
    for (unsigned i = 0; i < n; ++i) esyms[i] = str_symbol(enum_names[i]);
    sort r(*this, Helix_mk_enumeration_sort(ctx_, str_symbol(name), n, esyms.data(), cdecls.data(), tdecls.data()));
    check_error();
    for (unsigned i = 0; i < n; ++i) {
        cs.push_back(func_decl(*this, cdecls[i]));
        ts.push_back(func_decl(*this, tdecls[i]));
    }
    return r;
}

inline func_decl context::function(const symbol& name, unsigned arity, const sort* domain, const sort& range) {
    std::vector<Helix_sort> ds(arity);
    for (unsigned i = 0; i < arity; ++i) ds[i] = domain[i];
    func_decl r(*this, Helix_mk_func_decl(ctx_, name, arity, ds.data(), range));
    check_error();
    return r;
}
inline func_decl context::function(const char* name, unsigned arity, const sort* domain, const sort& range) {
    return function(str_symbol(name), arity, domain, range);
}
inline func_decl context::function(const symbol& name, const sort_vector& domain, const sort& range) {
    std::vector<Helix_sort> ds;
    ds.reserve(domain.size());
    for (unsigned i = 0; i < domain.size(); ++i) ds.push_back(domain[i]);
    func_decl r(*this, Helix_mk_func_decl(ctx_, name, static_cast<unsigned>(ds.size()), ds.data(), range));
    check_error();
    return r;
}
inline func_decl context::function(const char* name, const sort& d1, const sort& range) {
    return function(name, 1, &d1, range);
}
inline func_decl context::function(const char* name, const sort& d1, const sort& d2, const sort& range) {
    sort ds[2] = {d1, d2};
    return function(name, 2, ds, range);
}
inline func_decl context::function(const char* name, const sort& d1, const sort& d2, const sort& d3, const sort& range) {
    sort ds[3] = {d1, d2, d3};
    return function(name, 3, ds, range);
}
inline func_decl context::function(const char* name, const sort& d1, const sort& d2, const sort& d3, const sort& d4, const sort& range) {
    sort ds[4] = {d1, d2, d3, d4};
    return function(name, 4, ds, range);
}
inline func_decl context::function(const char* name, const sort& d1, const sort& d2, const sort& d3, const sort& d4, const sort& d5, const sort& range) {
    sort ds[5] = {d1, d2, d3, d4, d5};
    return function(name, 5, ds, range);
}
inline func_decl context::function(const char* name, const sort_vector& domain, const sort& range) {
    return function(str_symbol(name), domain, range);
}
inline func_decl context::function(const std::string& name, const sort_vector& domain, const sort& range) {
    return function(name.c_str(), domain, range);
}

// Z3-style free function declarations (ADL / unqualified helix::function(...))
inline func_decl function(const symbol& name, unsigned arity, const sort* domain, const sort& range) {
    return range.ctx().function(name, arity, domain, range);
}
inline func_decl function(const char* name, unsigned arity, const sort* domain, const sort& range) {
    return range.ctx().function(name, arity, domain, range);
}
inline func_decl function(const char* name, const sort& domain, const sort& range) {
    return range.ctx().function(name, domain, range);
}
inline func_decl function(const char* name, const sort& d1, const sort& d2, const sort& range) {
    return range.ctx().function(name, d1, d2, range);
}
inline func_decl function(const char* name, const sort& d1, const sort& d2, const sort& d3, const sort& range) {
    return range.ctx().function(name, d1, d2, d3, range);
}
inline func_decl function(const char* name, const sort& d1, const sort& d2, const sort& d3, const sort& d4, const sort& range) {
    return range.ctx().function(name, d1, d2, d3, d4, range);
}
inline func_decl function(const char* name, const sort& d1, const sort& d2, const sort& d3, const sort& d4, const sort& d5, const sort& range) {
    return range.ctx().function(name, d1, d2, d3, d4, d5, range);
}
inline func_decl function(const symbol& name, const sort_vector& domain, const sort& range) {
    return range.ctx().function(name, domain, range);
}
inline func_decl function(const char* name, const sort_vector& domain, const sort& range) {
    return range.ctx().function(name, domain, range);
}
inline func_decl function(const std::string& name, const sort_vector& domain, const sort& range) {
    return range.ctx().function(name.c_str(), domain, range);
}

inline expr context::constant(const symbol& name, const sort& s) { expr r(*this, Helix_mk_const(ctx_, name, s)); check_error(); return r; }
inline expr context::constant(const char* name, const sort& s) { return constant(str_symbol(name), s); }
inline expr context::constant(const std::string& name, const sort& s) { return constant(name.c_str(), s); }
inline expr context::bool_const(const char* name) { return constant(name, bool_sort()); }
inline expr context::bool_const(const std::string& name) { return bool_const(name.c_str()); }
inline expr context::int_const(const char* name) { return constant(name, int_sort()); }
inline expr context::int_const(const std::string& name) { return int_const(name.c_str()); }
inline expr context::real_const(const char* name) { return constant(name, real_sort()); }
inline expr context::real_const(const std::string& name) { return real_const(name.c_str()); }
inline expr context::bv_const(const char* name, unsigned sz) { return constant(name, bv_sort(sz)); }
inline expr context::bv_const(const std::string& name, unsigned sz) { return bv_const(name.c_str(), sz); }
inline expr context::ff_const(const char* name, const sort& s) { return constant(name, s); }
inline expr context::ff_const(const std::string& name, const sort& s) { return constant(name.c_str(), s); }
inline expr context::ff_const(const char* name, const char* size) { return constant(name, ff_sort(size)); }
inline expr context::ff_const(const std::string& name, const std::string& size) { return constant(name.c_str(), ff_sort(size)); }
inline expr context::ff_const(const char* name, uint64_t size) { return constant(name, ff_sort(size)); }
inline expr context::fpa_const(const char* name, unsigned ebits, unsigned sbits) { return constant(name, fpa_sort(ebits, sbits)); }
inline expr context::fpa_const(const std::string& name, unsigned ebits, unsigned sbits) { return fpa_const(name.c_str(), ebits, sbits); }
inline expr context::fpa_rm_const(const char* name) { return constant(name, fpa_rounding_mode()); }
inline expr context::fpa_rm_const(const std::string& name) { return fpa_rm_const(name.c_str()); }
inline expr context::fresh_const(const char* prefix, const sort& s) { expr r(*this, Helix_mk_fresh_const(ctx_, prefix, s)); check_error(); return r; }

inline expr context::bool_val(bool b) { return expr(*this, b ? Helix_mk_true(ctx_) : Helix_mk_false(ctx_)); }
inline expr context::int_val(int n) { return expr(*this, Helix_mk_int(ctx_, n, int_sort())); }
inline expr context::int_val(unsigned n) { return expr(*this, Helix_mk_unsigned_int(ctx_, n, int_sort())); }
inline expr context::int_val(int64_t n) { return expr(*this, Helix_mk_int64(ctx_, n, int_sort())); }
inline expr context::int_val(uint64_t n) { return expr(*this, Helix_mk_unsigned_int64(ctx_, n, int_sort())); }
inline expr context::int_val(const char* n) { expr r(*this, Helix_mk_numeral(ctx_, n, int_sort())); check_error(); return r; }
inline expr context::real_val(int n) { return expr(*this, Helix_mk_int(ctx_, n, real_sort())); }
inline expr context::real_val(unsigned n) { return expr(*this, Helix_mk_unsigned_int(ctx_, n, real_sort())); }
inline expr context::real_val(int64_t n) { return expr(*this, Helix_mk_int64(ctx_, n, real_sort())); }
inline expr context::real_val(uint64_t n) { return expr(*this, Helix_mk_unsigned_int64(ctx_, n, real_sort())); }
inline expr context::real_val(int64_t n, int64_t d) {
    std::string frac = std::to_string(n) + "/" + std::to_string(d);
    return real_val(frac.c_str());
}
inline expr context::real_val(const char* n) { expr r(*this, Helix_mk_numeral(ctx_, n, real_sort())); check_error(); return r; }
inline expr context::bv_val(int n, unsigned sz) { return expr(*this, Helix_mk_int(ctx_, n, bv_sort(sz))); }
inline expr context::bv_val(unsigned n, unsigned sz) { return expr(*this, Helix_mk_unsigned_int(ctx_, n, bv_sort(sz))); }
inline expr context::bv_val(int64_t n, unsigned sz) { return expr(*this, Helix_mk_int64(ctx_, n, bv_sort(sz))); }
inline expr context::bv_val(uint64_t n, unsigned sz) { return expr(*this, Helix_mk_unsigned_int64(ctx_, n, bv_sort(sz))); }
inline expr context::bv_val(const char* n, unsigned sz) { expr r(*this, Helix_mk_numeral(ctx_, n, bv_sort(sz))); check_error(); return r; }
inline expr context::bv_val(unsigned sz, const bool* bits) { expr r(*this, Helix_mk_bv_numeral(ctx_, sz, bits)); check_error(); return r; }
inline expr context::ff_val(int n, const sort& s) { expr r(*this, Helix_mk_int(ctx_, n, s)); check_error(); return r; }
inline expr context::ff_val(unsigned n, const sort& s) { expr r(*this, Helix_mk_unsigned_int(ctx_, n, s)); check_error(); return r; }
inline expr context::ff_val(int64_t n, const sort& s) { expr r(*this, Helix_mk_int64(ctx_, n, s)); check_error(); return r; }
inline expr context::ff_val(uint64_t n, const sort& s) { expr r(*this, Helix_mk_unsigned_int64(ctx_, n, s)); check_error(); return r; }
inline expr context::ff_val(const char* n, const sort& s) { expr r(*this, Helix_mk_ff_numeral(ctx_, n, s)); check_error(); return r; }
inline expr context::ff_val(const std::string& n, const sort& s) { return ff_val(n.c_str(), s); }
inline expr context::ff_val(int64_t n, uint64_t size) { return ff_val(n, ff_sort(size)); }
inline expr context::ff_val(const char* n, const char* size) { return ff_val(n, ff_sort(size)); }
inline expr context::fpa_val(float v) { return fpa_val(v, fpa_sort<32>()); }
inline expr context::fpa_val(double v) { return fpa_val(v, fpa_sort<64>()); }
inline expr context::fpa_val(float v, const sort& s) { expr r(*this, Helix_mk_fpa_numeral_float(ctx_, v, s)); check_error(); return r; }
inline expr context::fpa_val(double v, const sort& s) { expr r(*this, Helix_mk_fpa_numeral_double(ctx_, v, s)); check_error(); return r; }
inline expr context::fpa_val(int v, const sort& s) { expr r(*this, Helix_mk_fpa_numeral_int(ctx_, v, s)); check_error(); return r; }
inline expr context::num_val(int n, const sort& s) { expr r(*this, Helix_mk_int(ctx_, n, s)); check_error(); return r; }
inline expr context::num_val(unsigned n, const sort& s) { expr r(*this, Helix_mk_unsigned_int(ctx_, n, s)); check_error(); return r; }
inline expr context::num_val(int64_t n, const sort& s) { expr r(*this, Helix_mk_int64(ctx_, n, s)); check_error(); return r; }
inline expr context::num_val(uint64_t n, const sort& s) { expr r(*this, Helix_mk_unsigned_int64(ctx_, n, s)); check_error(); return r; }
inline expr context::num_val(const char* n, const sort& s) { expr r(*this, Helix_mk_numeral(ctx_, n, s)); check_error(); return r; }

inline expr_vector parser_context::parse_string(const char* s) {
    expr_vector r(ctx(), Helix_parser_context_from_string(ctx(), pc_, s));
    check_error();
    return r;
}

inline expr_vector context::parse_string(const char* str) {
    expr_vector r(*this, Helix_parse_smtlib2_string(ctx_, str));
    check_error();
    return r;
}
inline expr_vector context::parse_file(const char* filename) {
    expr_vector r(*this, Helix_parse_smtlib2_file(ctx_, filename));
    check_error();
    return r;
}
inline expr_vector context::parse_string(const char* str, const sort_vector& sorts, const func_decl_vector& decls) {
    std::vector<Helix_symbol> sn(sorts.size()), dn(decls.size());
    std::vector<Helix_sort> ss(sorts.size());
    std::vector<Helix_func_decl> ds(decls.size());
    for (unsigned i = 0; i < sorts.size(); ++i) { sn[i] = sorts[i].name(); ss[i] = sorts[i]; }
    for (unsigned i = 0; i < decls.size(); ++i) { dn[i] = decls[i].name(); ds[i] = decls[i]; }
    expr_vector r(*this, Helix_parse_smtlib2_string_with_decls(
        ctx_, str,
        static_cast<unsigned>(ss.size()), sn.empty() ? nullptr : sn.data(), ss.empty() ? nullptr : ss.data(),
        static_cast<unsigned>(ds.size()), dn.empty() ? nullptr : dn.data(), ds.empty() ? nullptr : ds.data()));
    check_error();
    return r;
}
inline expr_vector context::parse_file(const char* filename, const sort_vector& sorts, const func_decl_vector& decls) {
    std::vector<Helix_symbol> sn(sorts.size()), dn(decls.size());
    std::vector<Helix_sort> ss(sorts.size());
    std::vector<Helix_func_decl> ds(decls.size());
    for (unsigned i = 0; i < sorts.size(); ++i) { sn[i] = sorts[i].name(); ss[i] = sorts[i]; }
    for (unsigned i = 0; i < decls.size(); ++i) { dn[i] = decls[i].name(); ds[i] = decls[i]; }
    expr_vector r(*this, Helix_parse_smtlib2_file_with_decls(
        ctx_, filename,
        static_cast<unsigned>(ss.size()), sn.empty() ? nullptr : sn.data(), ss.empty() ? nullptr : ss.data(),
        static_cast<unsigned>(ds.size()), dn.empty() ? nullptr : dn.data(), ds.empty() ? nullptr : ds.data()));
    check_error();
    return r;
}

inline std::vector<Helix_app> to_apps(const expr_vector& bounds) {
    std::vector<Helix_app> apps;
    apps.reserve(bounds.size());
    for (unsigned i = 0; i < bounds.size(); ++i) {
        if (!Helix_is_app(bounds.ctx(), bounds[i])) {
            if (bounds.ctx().enable_exceptions()) {
                HELIX_THROW(exception("model projection bounds must be applications"));
            }
            apps.clear();
            return apps;
        }
        apps.push_back(Helix_to_app(bounds.ctx(), bounds[i]));
    }
    return apps;
}

inline expr qe_model_project(const model& m, const expr_vector& bounds, const expr& body) {
    check_context(m, bounds);
    check_context(m, body);
    std::vector<Helix_app> raw = to_apps(bounds);
    if (bounds.size() > 0 && raw.empty()) return expr(m.ctx());
    expr r(m.ctx(), Helix_qe_model_project(m.ctx(), m, static_cast<unsigned>(raw.size()),
                                           raw.empty() ? nullptr : raw.data(), body));
    m.check_error();
    return r;
}

inline expr model_extrapolate(const model& m, const expr& fml) {
    check_context(m, fml);
    expr r(m.ctx(), Helix_model_extrapolate(m.ctx(), m, fml));
    m.check_error();
    return r;
}

inline expr qe_lite(expr_vector& vars, const expr& body) {
    check_context(vars, body);
    expr r(vars.ctx(), Helix_qe_lite(vars.ctx(), vars, body));
    vars.check_error();
    return r;
}

inline expr qe_model_project_skolem(const model& m, const expr_vector& bounds, const expr& body, ast_map& map) {
    check_context(m, bounds);
    check_context(m, body);
    check_context(m, map);
    std::vector<Helix_app> raw = to_apps(bounds);
    if (bounds.size() > 0 && raw.empty()) return expr(m.ctx());
    expr r(m.ctx(), Helix_qe_model_project_skolem(m.ctx(), m, static_cast<unsigned>(raw.size()),
                                                  raw.empty() ? nullptr : raw.data(), body, map));
    m.check_error();
    return r;
}

inline expr qe_model_project_with_witness(const model& m, const expr_vector& bounds, const expr& body, ast_map& map) {
    check_context(m, bounds);
    check_context(m, body);
    check_context(m, map);
    std::vector<Helix_app> raw = to_apps(bounds);
    if (bounds.size() > 0 && raw.empty()) return expr(m.ctx());
    expr r(m.ctx(), Helix_qe_model_project_with_witness(m.ctx(), m, static_cast<unsigned>(raw.size()),
                                                        raw.empty() ? nullptr : raw.data(), body, map));
    m.check_error();
    return r;
}

inline func_decl context::recfun(const symbol& name, unsigned arity, const sort* domain, const sort& range) {
    std::vector<Helix_sort> dom(arity);
    for (unsigned i = 0; i < arity; ++i) dom[i] = domain[i];
    func_decl r(*this, Helix_mk_rec_func_decl(ctx_, name, arity, dom.empty() ? nullptr : dom.data(), range));
    check_error();
    return r;
}
inline func_decl context::recfun(const symbol& name, const sort_vector& domain, const sort& range) {
    std::vector<Helix_sort> dom;
    dom.reserve(domain.size());
    for (unsigned i = 0; i < domain.size(); ++i) dom.push_back(domain[i]);
    func_decl r(*this, Helix_mk_rec_func_decl(ctx_, name, static_cast<unsigned>(dom.size()),
                                              dom.empty() ? nullptr : dom.data(), range));
    check_error();
    return r;
}
inline func_decl context::recfun(const char* name, const sort_vector& domain, const sort& range) {
    return recfun(str_symbol(name), domain, range);
}
inline func_decl context::recfun(const char* name, unsigned arity, const sort* domain, const sort& range) {
    return recfun(str_symbol(name), arity, domain, range);
}
inline func_decl context::recfun(const char* name, const sort& domain, const sort& range) {
    return recfun(str_symbol(name), 1, &domain, range);
}
inline func_decl context::recfun(const char* name, const sort& d1, const sort& d2, const sort& range) {
    sort dom[2] = {d1, d2};
    return recfun(str_symbol(name), 2, dom, range);
}
inline void context::recdef(func_decl decl, const expr_vector& args, const expr& body) {
    std::vector<Helix_ast> raw;
    raw.reserve(args.size());
    for (unsigned i = 0; i < args.size(); ++i) raw.push_back(args[i]);
    Helix_add_rec_def(ctx_, decl, static_cast<unsigned>(raw.size()), raw.empty() ? nullptr : raw.data(), body);
    check_error();
}

inline expr func_decl::to_arg_expr(const expr& e) const { return e; }
template <typename T, std::enable_if_t<is_non_bool_integral_v<T>, int>>
inline expr func_decl::to_arg_expr(unsigned i, T v) const { return detail::to_domain_expr(ctx(), domain(i), v); }
inline expr func_decl::to_arg_expr(unsigned, bool v) const { return ctx().bool_val(v); }

inline expr func_decl::operator()() const {
    expr r(ctx(), Helix_mk_app(ctx(), *this, 0, nullptr));
    check_error();
    return r;
}
inline expr func_decl::operator()(unsigned n, const expr* args) const {
    std::vector<Helix_ast> raw(n);
    for (unsigned i = 0; i < n; ++i) raw[i] = args[i];
    expr r(ctx(), Helix_mk_app(ctx(), *this, n, raw.data()));
    check_error();
    return r;
}
inline expr func_decl::operator()(const expr_vector& args) const {
    std::vector<Helix_ast> raw;
    raw.reserve(args.size());
    for (unsigned i = 0; i < args.size(); ++i) raw.push_back(args[i]);
    expr r(ctx(), Helix_mk_app(ctx(), *this, static_cast<unsigned>(raw.size()), raw.data()));
    check_error();
    return r;
}
inline expr func_decl::operator()(const expr& a) const {
    Helix_ast args[1] = {a};
    expr r(ctx(), Helix_mk_app(ctx(), *this, 1, args));
    check_error();
    return r;
}
inline expr func_decl::operator()(const expr& a1, const expr& a2) const {
    Helix_ast args[2] = {a1, a2};
    expr r(ctx(), Helix_mk_app(ctx(), *this, 2, args));
    check_error();
    return r;
}
inline expr func_decl::operator()(const expr& a1, const expr& a2, const expr& a3) const {
    Helix_ast args[3] = {a1, a2, a3};
    expr r(ctx(), Helix_mk_app(ctx(), *this, 3, args));
    check_error();
    return r;
}
inline expr func_decl::operator()(const expr& a1, const expr& a2, const expr& a3, const expr& a4) const {
    Helix_ast args[4] = {a1, a2, a3, a4};
    expr r(ctx(), Helix_mk_app(ctx(), *this, 4, args));
    check_error();
    return r;
}
inline expr func_decl::operator()(const expr& a1, const expr& a2, const expr& a3, const expr& a4, const expr& a5) const {
    Helix_ast args[5] = {a1, a2, a3, a4, a5};
    expr r(ctx(), Helix_mk_app(ctx(), *this, 5, args));
    check_error();
    return r;
}
template <typename T, std::enable_if_t<is_non_bool_integral_v<T> || std::is_same_v<T, bool>, int>>
inline expr func_decl::operator()(T a) const { return (*this)(to_arg_expr(0, a)); }
template <typename T, std::enable_if_t<is_non_bool_integral_v<T> || std::is_same_v<T, bool>, int>>
inline expr func_decl::operator()(const expr& a1, T a2) const { return (*this)(a1, to_arg_expr(1, a2)); }
template <typename T, std::enable_if_t<is_non_bool_integral_v<T> || std::is_same_v<T, bool>, int>>
inline expr func_decl::operator()(T a1, const expr& a2) const { return (*this)(to_arg_expr(0, a1), a2); }
template <typename T1, typename T2,
          std::enable_if_t<(is_non_bool_integral_v<T1> || std::is_same_v<T1, bool>) &&
                           (is_non_bool_integral_v<T2> || std::is_same_v<T2, bool>), int>>
inline expr func_decl::operator()(T1 a1, T2 a2) const { return (*this)(to_arg_expr(0, a1), to_arg_expr(1, a2)); }
template <typename... Args, std::enable_if_t<is_mixed_func_args_v<Args...>, int>>
inline expr func_decl::operator()(const Args&... args) const {
    std::vector<expr> converted;
    converted.reserve(sizeof...(Args));
    unsigned idx = 0;
    auto push_one = [&](const auto& a) {
        using D = std::decay_t<decltype(a)>;
        if constexpr (std::is_same_v<D, expr>) {
            converted.push_back(a);
            ++idx;
        } else {
            converted.push_back(to_arg_expr(idx++, a));
        }
    };
    (push_one(args), ...);
    return (*this)(static_cast<unsigned>(converted.size()), converted.data());
}

inline expr expr::substitute(const expr_vector& from, const expr_vector& to) const {
    assert(from.size() == to.size());
    std::vector<Helix_ast> rf, rt;
    rf.reserve(from.size());
    rt.reserve(to.size());
    for (unsigned i = 0; i < from.size(); ++i) {
        rf.push_back(from[i]);
        rt.push_back(to[i]);
    }
    expr r(ctx(), Helix_substitute(ctx(), ast_, static_cast<unsigned>(rf.size()), rf.data(), rt.data()));
    check_error();
    return r;
}
inline expr expr::substitute(const expr& from, const expr& to) const {
    check_context(*this, from);
    check_context(*this, to);
    Helix_ast rf[1] = {from};
    Helix_ast rt[1] = {to};
    expr r(ctx(), Helix_substitute(ctx(), ast_, 1, rf, rt));
    check_error();
    return r;
}
inline expr expr::substitute(const func_decl_vector& funs, const expr_vector& bodies) const {
    check_context(*this, funs);
    check_context(*this, bodies);
    if (funs.size() != bodies.size()) {
        if (ctx().enable_exceptions()) HELIX_THROW(exception("substitute_funs: funs and bodies size mismatch"));
        return expr(ctx());
    }
    std::vector<Helix_func_decl> rf;
    std::vector<Helix_ast> rt;
    rf.reserve(funs.size());
    rt.reserve(bodies.size());
    for (unsigned i = 0; i < funs.size(); ++i) {
        rf.push_back(funs[i]);
        rt.push_back(bodies[i]);
    }
    expr r(ctx(), Helix_substitute_funs(ctx(), ast_, static_cast<unsigned>(rf.size()), rf.data(), rt.data()));
    check_error();
    return r;
}
inline expr expr::substitute_vars(const expr_vector& to) const {
    check_context(*this, to);
    std::vector<Helix_ast> rt;
    rt.reserve(to.size());
    for (unsigned i = 0; i < to.size(); ++i) rt.push_back(to[i]);
    expr r(ctx(), Helix_substitute_vars(ctx(), ast_, static_cast<unsigned>(rt.size()), rt.data()));
    check_error();
    return r;
}
inline expr_vector expr::args() const {
    expr_vector vec(ctx());
    unsigned n = num_args();
    for (unsigned i = 0; i < n; ++i) vec.push_back(arg(i));
    return vec;
}
inline expr expr::update(const expr_vector& new_args) const {
    check_context(*this, new_args);
    std::vector<Helix_ast> raw;
    raw.reserve(new_args.size());
    for (unsigned i = 0; i < new_args.size(); ++i) raw.push_back(new_args[i]);
    expr r(ctx(), Helix_update_term(ctx(), ast_, static_cast<unsigned>(raw.size()), raw.data()));
    check_error();
    return r;
}
inline expr expr::update(unsigned n, const expr* new_args) const {
    std::vector<Helix_ast> raw(n);
    for (unsigned i = 0; i < n; ++i) raw[i] = new_args[i];
    expr r(ctx(), Helix_update_term(ctx(), ast_, n, raw.data()));
    check_error();
    return r;
}
inline expr expr::update_field(const func_decl& field_access, const expr& new_value) const {
    check_context(*this, field_access);
    check_context(*this, new_value);
    expr r(ctx(), Helix_datatype_update_field(ctx(), field_access, ast_, new_value));
    check_error();
    return r;
}
inline expr expr::bit2bool(unsigned i) const { return extract(i, i) == 1u; }
inline expr expr::ext_rotate_left(const expr& n) const { return helix::ext_rotate_left(*this, n); }
inline expr expr::ext_rotate_right(const expr& n) const { return helix::ext_rotate_right(*this, n); }

inline expr expr::operator[](const expr& i) const { return select(*this, i); }
template <typename T, std::enable_if_t<is_non_bool_integral_v<T>, int>>
inline expr expr::operator[](T i) const { return select(*this, i); }

// Floating-point helpers
inline expr fpa_rne(context& c) { expr r(c, Helix_mk_fpa_rne(c)); c.check_error(); return r; }
inline expr fpa_rna(context& c) { expr r(c, Helix_mk_fpa_rna(c)); c.check_error(); return r; }
inline expr fpa_rtp(context& c) { expr r(c, Helix_mk_fpa_rtp(c)); c.check_error(); return r; }
inline expr fpa_rtn(context& c) { expr r(c, Helix_mk_fpa_rtn(c)); c.check_error(); return r; }
inline expr fpa_rtz(context& c) { expr r(c, Helix_mk_fpa_rtz(c)); c.check_error(); return r; }
inline expr fpa_nan(const sort& s) { expr r(s.ctx(), Helix_mk_fpa_nan(s.ctx(), s)); s.check_error(); return r; }
inline expr fpa_pos_inf(const sort& s) { expr r(s.ctx(), Helix_mk_fpa_inf(s.ctx(), s, false)); s.check_error(); return r; }
inline expr fpa_neg_inf(const sort& s) { expr r(s.ctx(), Helix_mk_fpa_inf(s.ctx(), s, true)); s.check_error(); return r; }
inline expr fpa_pos_zero(const sort& s) { expr r(s.ctx(), Helix_mk_fpa_zero(s.ctx(), s, false)); s.check_error(); return r; }
inline expr fpa_neg_zero(const sort& s) { expr r(s.ctx(), Helix_mk_fpa_zero(s.ctx(), s, true)); s.check_error(); return r; }
inline expr fpa_fp(const expr& sgn, const expr& exp, const expr& sig) {
    check_context(sgn, exp); check_context(sgn, sig);
    expr r(sgn.ctx(), Helix_mk_fpa_fp(sgn.ctx(), sgn, exp, sig)); sgn.check_error(); return r;
}
inline expr fpa_abs(const expr& a) { expr r(a.ctx(), Helix_mk_fpa_abs(a.ctx(), a)); a.check_error(); return r; }
inline expr fpa_neg(const expr& a) { expr r(a.ctx(), Helix_mk_fpa_neg(a.ctx(), a)); a.check_error(); return r; }
inline expr fpa_add(const expr& rm, const expr& a, const expr& b) {
    check_context(rm, a); check_context(rm, b);
    expr r(rm.ctx(), Helix_mk_fpa_add(rm.ctx(), rm, a, b)); rm.check_error(); return r;
}
inline expr fpa_sub(const expr& rm, const expr& a, const expr& b) {
    check_context(rm, a); check_context(rm, b);
    expr r(rm.ctx(), Helix_mk_fpa_sub(rm.ctx(), rm, a, b)); rm.check_error(); return r;
}
inline expr fpa_mul(const expr& rm, const expr& a, const expr& b) {
    check_context(rm, a); check_context(rm, b);
    expr r(rm.ctx(), Helix_mk_fpa_mul(rm.ctx(), rm, a, b)); rm.check_error(); return r;
}
inline expr fpa_div(const expr& rm, const expr& a, const expr& b) {
    check_context(rm, a); check_context(rm, b);
    expr r(rm.ctx(), Helix_mk_fpa_div(rm.ctx(), rm, a, b)); rm.check_error(); return r;
}
inline expr fpa_fma(const expr& rm, const expr& a, const expr& b, const expr& c) {
    check_context(rm, a); check_context(rm, b); check_context(rm, c);
    expr r(rm.ctx(), Helix_mk_fpa_fma(rm.ctx(), rm, a, b, c)); rm.check_error(); return r;
}
inline expr fpa_sqrt(const expr& rm, const expr& a) {
    check_context(rm, a);
    expr r(rm.ctx(), Helix_mk_fpa_sqrt(rm.ctx(), rm, a)); rm.check_error(); return r;
}
inline expr fpa_rem(const expr& a, const expr& b) {
    check_context(a, b);
    expr r(a.ctx(), Helix_mk_fpa_rem(a.ctx(), a, b)); a.check_error(); return r;
}
inline expr fpa_round_to_integral(const expr& rm, const expr& a) {
    check_context(rm, a);
    expr r(rm.ctx(), Helix_mk_fpa_round_to_integral(rm.ctx(), rm, a)); rm.check_error(); return r;
}
inline expr fpa_min(const expr& a, const expr& b) {
    check_context(a, b);
    expr r(a.ctx(), Helix_mk_fpa_min(a.ctx(), a, b)); a.check_error(); return r;
}
inline expr fpa_max(const expr& a, const expr& b) {
    check_context(a, b);
    expr r(a.ctx(), Helix_mk_fpa_max(a.ctx(), a, b)); a.check_error(); return r;
}
inline expr fpa_eq(const expr& a, const expr& b) {
    check_context(a, b);
    expr r(a.ctx(), Helix_mk_fpa_eq(a.ctx(), a, b)); a.check_error(); return r;
}
inline expr fpa_lt(const expr& a, const expr& b) {
    check_context(a, b);
    expr r(a.ctx(), Helix_mk_fpa_lt(a.ctx(), a, b)); a.check_error(); return r;
}
inline expr fpa_le(const expr& a, const expr& b) {
    check_context(a, b);
    expr r(a.ctx(), Helix_mk_fpa_leq(a.ctx(), a, b)); a.check_error(); return r;
}
inline expr fpa_gt(const expr& a, const expr& b) {
    check_context(a, b);
    expr r(a.ctx(), Helix_mk_fpa_gt(a.ctx(), a, b)); a.check_error(); return r;
}
inline expr fpa_ge(const expr& a, const expr& b) {
    check_context(a, b);
    expr r(a.ctx(), Helix_mk_fpa_geq(a.ctx(), a, b)); a.check_error(); return r;
}
inline expr fpa_is_normal(const expr& a) { expr r(a.ctx(), Helix_mk_fpa_is_normal(a.ctx(), a)); a.check_error(); return r; }
inline expr fpa_is_subnormal(const expr& a) { expr r(a.ctx(), Helix_mk_fpa_is_subnormal(a.ctx(), a)); a.check_error(); return r; }
inline expr fpa_is_zero(const expr& a) { expr r(a.ctx(), Helix_mk_fpa_is_zero(a.ctx(), a)); a.check_error(); return r; }
inline expr fpa_is_inf(const expr& a) { expr r(a.ctx(), Helix_mk_fpa_is_infinite(a.ctx(), a)); a.check_error(); return r; }
inline expr fpa_is_nan(const expr& a) { expr r(a.ctx(), Helix_mk_fpa_is_nan(a.ctx(), a)); a.check_error(); return r; }
inline expr fpa_is_negative(const expr& a) { expr r(a.ctx(), Helix_mk_fpa_is_negative(a.ctx(), a)); a.check_error(); return r; }
inline expr fpa_is_positive(const expr& a) { expr r(a.ctx(), Helix_mk_fpa_is_positive(a.ctx(), a)); a.check_error(); return r; }
inline expr fpa_to_fp_bv(const expr& bv, const sort& s) {
    check_context(bv, s);
    expr r(bv.ctx(), Helix_mk_fpa_to_fp_bv(bv.ctx(), bv, s)); bv.check_error(); return r;
}
inline expr fpa_to_fp(const expr& rm, const expr& t, const sort& s) {
    check_context(rm, t); check_context(rm, s);
    sort ts = t.get_sort();
    Helix_ast raw = nullptr;
    if (ts.is_fpa()) {
        raw = Helix_mk_fpa_to_fp_float(rm.ctx(), rm, t, s);
    } else if (ts.is_bv()) {
        raw = Helix_mk_fpa_to_fp_signed(rm.ctx(), rm, t, s);
    } else {
        raw = Helix_mk_fpa_to_fp_real(rm.ctx(), rm, t, s);
    }
    rm.check_error();
    return expr(rm.ctx(), raw);
}
inline expr fpa_to_fp_unsigned(const expr& rm, const expr& bv, const sort& s) {
    check_context(rm, bv); check_context(rm, s);
    expr r(rm.ctx(), Helix_mk_fpa_to_fp_unsigned(rm.ctx(), rm, bv, s)); rm.check_error(); return r;
}
inline expr fpa_to_ubv(const expr& rm, const expr& fp, unsigned sz) {
    check_context(rm, fp);
    expr r(rm.ctx(), Helix_mk_fpa_to_ubv(rm.ctx(), rm, fp, sz)); rm.check_error(); return r;
}
inline expr fpa_to_sbv(const expr& rm, const expr& fp, unsigned sz) {
    check_context(rm, fp);
    expr r(rm.ctx(), Helix_mk_fpa_to_sbv(rm.ctx(), rm, fp, sz)); rm.check_error(); return r;
}
inline expr fpa_to_real(const expr& fp) {
    expr r(fp.ctx(), Helix_mk_fpa_to_real(fp.ctx(), fp)); fp.check_error(); return r;
}

// Special relations (Z3-compatible order & transitive-closure relations)
inline func_decl linear_order(const sort& a, unsigned index) {
    func_decl r(a.ctx(), Helix_mk_linear_order(a.ctx(), a, index));
    a.check_error();
    return r;
}
inline func_decl partial_order(const sort& a, unsigned index) {
    func_decl r(a.ctx(), Helix_mk_partial_order(a.ctx(), a, index));
    a.check_error();
    return r;
}
inline func_decl piecewise_linear_order(const sort& a, unsigned index) {
    func_decl r(a.ctx(), Helix_mk_piecewise_linear_order(a.ctx(), a, index));
    a.check_error();
    return r;
}
inline func_decl tree_order(const sort& a, unsigned index) {
    func_decl r(a.ctx(), Helix_mk_tree_order(a.ctx(), a, index));
    a.check_error();
    return r;
}
inline func_decl transitive_closure(const func_decl& f) {
    func_decl r(f.ctx(), Helix_mk_transitive_closure(f.ctx(), f));
    f.check_error();
    return r;
}

} // namespace helix
