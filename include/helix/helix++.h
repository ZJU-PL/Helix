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
 */

#include <helix/helix.h>

#include <cassert>
#include <cstdint>
#include <exception>
#include <initializer_list>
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
class ast;
class sort;
class func_decl;
class expr;
class model;
class stats;
class solver;
template <typename T> class ast_vector_tpl;
template <typename T> class cast_ast;
using ast_vector = ast_vector_tpl<ast>;
using expr_vector = ast_vector_tpl<expr>;
using sort_vector = ast_vector_tpl<sort>;
using func_decl_vector = ast_vector_tpl<func_decl>;
class ast_map;

template <typename T>
inline constexpr bool is_non_bool_integral_v = std::is_integral_v<T> && !std::is_same_v<T, bool>;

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
        if (e != HELIX_OK) {
            std::string msg = Helix_get_error_msg(ctx_, e);
            Helix_context_reset_error_code(ctx_);
            if (enable_exceptions_) HELIX_THROW(exception(msg));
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

    symbol str_symbol(const char* s);
    symbol int_symbol(int n);

    sort uninterpreted_sort(const char* name);
    sort bool_sort();
    sort int_sort();
    sort real_sort();
    sort bv_sort(unsigned sz);
    sort array_sort(const sort& dom, const sort& rng);
    sort tuple_sort(const char* name, unsigned n, const char* const* field_names,
                    const sort* field_sorts, func_decl& mk_decl, func_decl_vector& projs);
    sort enumeration_sort(const char* name, unsigned n, const char* const* enum_names,
                          func_decl_vector& cs, func_decl_vector& ts);

    func_decl function(const symbol& name, unsigned arity, const sort* domain, const sort& range);
    func_decl function(const char* name, unsigned arity, const sort* domain, const sort& range);
    func_decl function(const char* name, const sort& domain, const sort& range);
    func_decl function(const char* name, const sort& d1, const sort& d2, const sort& range);
    func_decl function(const char* name, const sort& d1, const sort& d2, const sort& d3, const sort& range);
    func_decl function(const char* name, const sort& d1, const sort& d2, const sort& d3, const sort& d4, const sort& range);
    func_decl function(const char* name, const sort_vector& domain, const sort& range);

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
    expr num_val(int n, const sort& s);
    expr num_val(unsigned n, const sort& s);
    expr num_val(int64_t n, const sort& s);
    expr num_val(uint64_t n, const sort& s);
    expr num_val(const char* n, const sort& s);

    expr_vector parse_string(const char* str);
    expr_vector parse_file(const char* filename);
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
    void check_error() const { if (ctx_) ctx_->check_error(); }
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
    std::string to_string() const { return std::string(Helix_params_to_string(ctx(), p_)); }
    friend std::ostream& operator<<(std::ostream& out, const params& p) { return out << p.to_string(); }
};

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
    friend bool eq(const ast& a, const ast& b) { return Helix_is_eq_ast(a.ctx(), a.ast_, b.ast_); }
    friend std::ostream& operator<<(std::ostream& out, const ast& a) { return out << a.to_string(); }
};

class sort : public ast {
public:
    sort() = default;
    sort(context& c) : ast(c) {}
    sort(context& c, Helix_sort s) : ast(c, s ? Helix_sort_to_ast(c, s) : nullptr) {}
    operator Helix_sort() const noexcept { return ast_ ? Helix_to_sort(ctx(), ast_) : nullptr; }

    Helix_sort_kind sort_kind() const { return Helix_get_sort_kind(ctx(), *this); }
    symbol name() const { return symbol(ctx(), Helix_get_sort_name(ctx(), *this)); }
    bool is_bool() const { return sort_kind() == HELIX_BOOL_SORT; }
    bool is_int() const { return sort_kind() == HELIX_INT_SORT; }
    bool is_real() const { return sort_kind() == HELIX_REAL_SORT; }
    bool is_arith() const { return is_int() || is_real(); }
    bool is_bv() const { return sort_kind() == HELIX_BV_SORT; }
    bool is_array() const { return sort_kind() == HELIX_ARRAY_SORT; }
    bool is_datatype() const { return sort_kind() == HELIX_DATATYPE_SORT; }
    unsigned bv_size() const { unsigned r = Helix_get_bv_sort_size(ctx(), *this); check_error(); return r; }
    sort array_domain() const { sort r(ctx(), Helix_get_array_sort_domain(ctx(), *this)); check_error(); return r; }
    sort array_range() const { sort r(ctx(), Helix_get_array_sort_range(ctx(), *this)); check_error(); return r; }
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
    bool is_const() const { return arity() == 0; }
    sort domain(unsigned i) const { sort r(ctx(), Helix_get_domain(ctx(), *this, i)); check_error(); return r; }
    sort range() const { sort r(ctx(), Helix_get_range(ctx(), *this)); check_error(); return r; }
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
    bool is_array() const { return get_sort().is_array(); }
    bool is_datatype() const { return get_sort().is_datatype(); }
    bool is_numeral() const { return Helix_is_numeral_ast(ctx(), ast_); }
    bool is_app() const { return Helix_is_app(ctx(), ast_); }
    bool is_var() const { return kind() == HELIX_VAR_AST; }
    bool is_const() const { return is_app() && num_args() == 0; }
    bool is_quantifier() const { return kind() == HELIX_QUANTIFIER_AST; }
    bool is_forall() const { return Helix_is_quantifier_forall(ctx(), ast_); }
    bool is_exists() const { return Helix_is_quantifier_exists(ctx(), ast_); }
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
    expr body() const { expr r(ctx(), Helix_get_quantifier_body(ctx(), ast_)); check_error(); return r; }

    bool is_numeral_i(int& i) const { bool r = Helix_get_numeral_int(ctx(), ast_, &i); check_error(); return r; }
    bool is_numeral_u(unsigned& u) const { bool r = Helix_get_numeral_uint(ctx(), ast_, &u); check_error(); return r; }
    bool is_numeral_i64(int64_t& i) const { bool r = Helix_get_numeral_int64(ctx(), ast_, &i); check_error(); return r; }
    bool is_numeral_u64(uint64_t& u) const { bool r = Helix_get_numeral_uint64(ctx(), ast_, &u); check_error(); return r; }
    bool is_numeral(std::string& s) const {
        if (!is_numeral()) return false;
        s = Helix_get_numeral_string(ctx(), ast_);
        check_error();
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
    std::string get_numeral_string() const {
        std::string s = Helix_get_numeral_string(ctx(), ast_);
        check_error();
        return s;
    }
    std::string get_decimal_string() const { return get_numeral_string(); }
    expr numerator() const { expr r(ctx(), Helix_get_numerator(ctx(), ast_)); check_error(); return r; }
    expr denominator() const { expr r(ctx(), Helix_get_denominator(ctx(), ast_)); check_error(); return r; }

    expr simplify() const { expr r(ctx(), Helix_simplify(ctx(), ast_)); check_error(); return r; }
    expr substitute(const expr_vector& from, const expr_vector& to) const;
    expr substitute(const expr& from, const expr& to) const;
    expr extract(unsigned hi, unsigned lo) const {
        expr r(ctx(), Helix_mk_extract(ctx(), hi, lo, ast_));
        check_error();
        return r;
    }
    expr repeat(unsigned i) const { expr r(ctx(), Helix_mk_repeat(ctx(), i, ast_)); check_error(); return r; }
    expr rotate_left(unsigned i) const { expr r(ctx(), Helix_mk_rotate_left(ctx(), i, ast_)); check_error(); return r; }
    expr rotate_right(unsigned i) const { expr r(ctx(), Helix_mk_rotate_right(ctx(), i, ast_)); check_error(); return r; }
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
        init(Helix_mk_ast_vector(c));
        for (unsigned i = 0; i < src.size(); ++i) {
            Helix_ast t = Helix_translate(src.ctx(), src[i], c);
            c.check_error();
            Helix_ast_vector_push(c, v_, t);
            c.check_error();
        }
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
    void push_back(const T& e) { Helix_ast_vector_push(ctx(), v_, static_cast<Helix_ast>(e)); check_error(); }
    void resize(unsigned n) { Helix_ast_vector_resize(ctx(), v_, n); check_error(); }
    void pop_back() { assert(size() > 0); resize(size() - 1); }
    ast_vector_tpl& set(unsigned i, const ast& e) {
        Helix_ast_vector_set(ctx(), v_, i, static_cast<Helix_ast>(e));
        check_error();
        return *this;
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
        const ast_vector_tpl* vec;
        unsigned idx;
        bool operator==(const iterator& o) const noexcept { return idx == o.idx; }
        bool operator!=(const iterator& o) const noexcept { return idx != o.idx; }
        iterator& operator++() noexcept { ++idx; return *this; }
        iterator operator++(int) noexcept { iterator tmp = *this; ++idx; return tmp; }
        T operator*() const { return (*vec)[idx]; }
    };
    iterator begin() const noexcept { return {this, 0}; }
    iterator end() const { return {this, size()}; }

    friend std::ostream& operator<<(std::ostream& out, const ast_vector_tpl& v) {
        return out << v.to_string();
    }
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
    bool contains(const ast& k) const { return Helix_ast_map_contains(ctx(), m_, k); }
    ast find(const ast& k) const { ast r(ctx(), Helix_ast_map_find(ctx(), m_, k)); check_error(); return r; }
    void insert(const ast& k, const ast& v) { Helix_ast_map_insert(ctx(), m_, k, v); check_error(); }
    void erase(const ast& k) { Helix_ast_map_erase(ctx(), m_, k); check_error(); }
    void reset() { Helix_ast_map_reset(ctx(), m_); check_error(); }
    unsigned size() const { return m_ ? Helix_ast_map_size(ctx(), m_) : 0; }
    bool empty() const { return size() == 0; }
    ast_vector keys() const { ast_vector r(ctx(), Helix_ast_map_keys(ctx(), m_)); check_error(); return r; }
    std::string to_string() const { return m_ ? std::string(Helix_ast_map_to_string(ctx(), m_)) : std::string(); }
    friend std::ostream& operator<<(std::ostream& out, const ast_map& m) { return out << m.to_string(); }
};

class model : public object {
    Helix_model m_ = nullptr;
    void init(Helix_model m) {
        m_ = m;
        if (m_) Helix_model_inc_ref(ctx(), m_);
    }
public:
    model() = default;
    model(context& c, Helix_model m) : object(c) { init(m); }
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
    unsigned num_consts() const { return m_ ? Helix_model_get_num_consts(ctx(), m_) : 0; }
    unsigned size() const { return num_consts(); }
    func_decl get_const_decl(unsigned i) const {
        func_decl f(ctx(), Helix_model_get_const_decl(ctx(), m_, i));
        check_error();
        return f;
    }
    func_decl operator[](unsigned i) const { return get_const_decl(i); }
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

class solver : public object {
    Helix_solver s_ = nullptr;
    void init(Helix_solver s) {
        s_ = s;
        if (s_) Helix_solver_inc_ref(ctx(), s_);
    }
public:
    explicit solver(context& c) : object(c) { init(Helix_mk_solver(c)); check_error(); }
    solver(context& c, const char* logic) : object(c) {
        init(Helix_mk_solver_for_logic(c, c.str_symbol(logic)));
        check_error();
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
    expr_vector unsat_core() const { expr_vector r(ctx(), Helix_solver_get_unsat_core(ctx(), s_)); check_error(); return r; }
    expr_vector unsat_assumptions() const { expr_vector r(ctx(), Helix_solver_get_unsat_assumptions(ctx(), s_)); check_error(); return r; }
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
    stats statistics() const { stats st(ctx(), Helix_solver_get_statistics(ctx(), s_)); check_error(); return st; }
    void interrupt() { Helix_solver_interrupt(ctx(), s_); }

    void from_string(const char* str) { Helix_solver_from_string(ctx(), s_, str); check_error(); }
    void from_file(const char* file) { Helix_solver_from_file(ctx(), s_, file); check_error(); }
    std::string to_smt2() const { std::string r = Helix_solver_to_string(ctx(), s_); check_error(); return r; }
    friend std::ostream& operator<<(std::ostream& out, const solver& s) { return out << s.to_smt2(); }
};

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
    Helix_ast r = a.is_bv() ? Helix_mk_bvneg(a.ctx(), a) : Helix_mk_unary_minus(a.ctx(), a);
    a.check_error();
    return expr(a.ctx(), r);
}

inline expr operator+(const expr& a, const expr& b) {
    check_context(a, b);
    Helix_ast r = nullptr;
    if (a.is_bv()) r = Helix_mk_bvadd(a.ctx(), a, b);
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
    Helix_ast r = Helix_mk_add(args.ctx(), static_cast<unsigned>(raw.size()), raw.data());
    args.check_error();
    return expr(args.ctx(), r);
}

inline expr operator-(const expr& a, const expr& b) {
    check_context(a, b);
    Helix_ast r = nullptr;
    if (a.is_bv()) r = Helix_mk_bvsub(a.ctx(), a, b);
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

inline expr operator%(const expr& a, const expr& b) {
    check_context(a, b);
    Helix_ast r = a.is_bv() ? Helix_mk_bvsmod(a.ctx(), a, b) : Helix_mk_mod(a.ctx(), a, b);
    a.check_error();
    return expr(a.ctx(), r);
}
template <typename T, std::enable_if_t<is_non_bool_integral_v<T>, int> = 0>
inline expr operator%(const expr& a, T b) { return a % detail::to_num_expr(a, b); }
template <typename T, std::enable_if_t<is_non_bool_integral_v<T>, int> = 0>
inline expr operator%(T a, const expr& b) { return detail::to_num_expr(b, a) % b; }

inline expr mod(const expr& a, const expr& b) {
    check_context(a, b);
    Helix_ast r = Helix_mk_mod(a.ctx(), a, b);
    a.check_error();
    return expr(a.ctx(), r);
}
template <typename T, std::enable_if_t<is_non_bool_integral_v<T>, int> = 0>
inline expr mod(const expr& a, T b) { return mod(a, detail::to_num_expr(a, b)); }
template <typename T, std::enable_if_t<is_non_bool_integral_v<T>, int> = 0>
inline expr mod(T a, const expr& b) { return mod(detail::to_num_expr(b, a), b); }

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
HELIX_DEF_BV_BINOP(nand, Helix_mk_bvnand)
HELIX_DEF_BV_BINOP(nor, Helix_mk_bvnor)
HELIX_DEF_BV_BINOP(xnor, Helix_mk_bvxnor)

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

// Z3-named no-overflow helpers (negations of Helix overflow predicates)
inline expr bvneg_no_overflow(const expr& a) { return !bvnego(a); }
inline expr bvadd_no_overflow(const expr& a, const expr& b, bool is_signed) {
    return is_signed ? !bvsaddo(a, b) : !bvuaddo(a, b);
}
inline expr bvsub_no_underflow(const expr& a, const expr& b, bool is_signed) {
    return is_signed ? !bvssubo(a, b) : !bvusubo(a, b);
}
inline expr bvmul_no_overflow(const expr& a, const expr& b, bool is_signed) {
    return is_signed ? !bvsmulo(a, b) : !bvumulo(a, b);
}
inline expr bvsdiv_no_overflow(const expr& a, const expr& b) { return !bvsdivo(a, b); }

// Arithmetic helpers
inline expr abs(const expr& a) { expr r(a.ctx(), Helix_mk_abs(a.ctx(), a)); a.check_error(); return r; }
inline expr to_real(const expr& a) { expr r(a.ctx(), Helix_mk_int2real(a.ctx(), a)); a.check_error(); return r; }
inline expr to_int(const expr& a) { expr r(a.ctx(), Helix_mk_real2int(a.ctx(), a)); a.check_error(); return r; }
inline expr is_int(const expr& a) { expr r(a.ctx(), Helix_mk_is_int(a.ctx(), a)); a.check_error(); return r; }
inline expr divisible(const expr& a, unsigned k) { expr r(a.ctx(), Helix_mk_divisible(a.ctx(), a, k)); a.check_error(); return r; }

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

// =========================================================================
// Quantifiers (mirrors z3++.h)
// =========================================================================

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

// =========================================================================
// Deferred inline implementations
// =========================================================================

inline symbol context::str_symbol(const char* s) { return symbol(*this, Helix_mk_string_symbol(ctx_, s)); }
inline symbol context::int_symbol(int n) { return symbol(*this, Helix_mk_int_symbol(ctx_, n)); }
inline sort context::uninterpreted_sort(const char* name) { sort r(*this, Helix_mk_uninterpreted_sort(ctx_, str_symbol(name))); check_error(); return r; }
inline sort context::bool_sort() { return sort(*this, Helix_mk_bool_sort(ctx_)); }
inline sort context::int_sort() { return sort(*this, Helix_mk_int_sort(ctx_)); }
inline sort context::real_sort() { return sort(*this, Helix_mk_real_sort(ctx_)); }
inline sort context::bv_sort(unsigned sz) { sort r(*this, Helix_mk_bv_sort(ctx_, sz)); check_error(); return r; }
inline sort context::array_sort(const sort& dom, const sort& rng) { sort r(*this, Helix_mk_array_sort(ctx_, dom, rng)); check_error(); return r; }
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
inline func_decl context::function(const char* name, const sort_vector& domain, const sort& range) {
    std::vector<Helix_sort> ds;
    ds.reserve(domain.size());
    for (unsigned i = 0; i < domain.size(); ++i) ds.push_back(domain[i]);
    func_decl r(*this, Helix_mk_func_decl(ctx_, str_symbol(name), static_cast<unsigned>(ds.size()), ds.data(), range));
    check_error();
    return r;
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
inline expr context::num_val(int n, const sort& s) { expr r(*this, Helix_mk_int(ctx_, n, s)); check_error(); return r; }
inline expr context::num_val(unsigned n, const sort& s) { expr r(*this, Helix_mk_unsigned_int(ctx_, n, s)); check_error(); return r; }
inline expr context::num_val(int64_t n, const sort& s) { expr r(*this, Helix_mk_int64(ctx_, n, s)); check_error(); return r; }
inline expr context::num_val(uint64_t n, const sort& s) { expr r(*this, Helix_mk_unsigned_int64(ctx_, n, s)); check_error(); return r; }
inline expr context::num_val(const char* n, const sort& s) { expr r(*this, Helix_mk_numeral(ctx_, n, s)); check_error(); return r; }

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

inline expr expr::operator[](const expr& i) const { return select(*this, i); }
template <typename T, std::enable_if_t<is_non_bool_integral_v<T>, int>>
inline expr expr::operator[](T i) const { return select(*this, i); }

} // namespace helix
