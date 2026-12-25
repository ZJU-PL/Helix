#pragma once

#include <poly/assignment.h>
#include <poly/feasibility_set.h>
#include <poly/integer.h>
#include <poly/interval.h>
#include <poly/monomial.h>
#include <poly/polynomial.h>
#include <poly/polynomial_context.h>
#include <poly/polynomial_hash_set.h>
#include <poly/polynomial_vector.h>
#include <poly/rational.h>
#include <poly/value.h>
#include <poly/variable_db.h>
#include <poly/variable_list.h>
#include <poly/variable_order.h>

#include <memory>

namespace helix::mcsat {

// === Zero-overhead custom deleters & unique_ptr aliases for LibPoly heap objects ===

struct LpPolyDeleter {
    void operator()(lp_polynomial_t* p) const noexcept {
        if (p) lp_polynomial_delete(p);
    }
};
using LpPolyPtr = std::unique_ptr<lp_polynomial_t, LpPolyDeleter>;

struct LpFeasibleSetDeleter {
    void operator()(lp_feasibility_set_t* s) const noexcept {
        if (s) lp_feasibility_set_delete(s);
    }
};
using LpFeasibleSetPtr = std::unique_ptr<lp_feasibility_set_t, LpFeasibleSetDeleter>;

struct LpPolyVecDeleter {
    void operator()(lp_polynomial_vector_t* v) const noexcept {
        if (v) lp_polynomial_vector_delete(v);
    }
};
using LpPolyVecPtr = std::unique_ptr<lp_polynomial_vector_t, LpPolyVecDeleter>;

struct LpAssignDeleter {
    void operator()(lp_assignment_t* a) const noexcept {
        if (a) lp_assignment_delete(a);
    }
};
using LpAssignPtr = std::unique_ptr<lp_assignment_t, LpAssignDeleter>;

struct LpIntervalAssignDeleter {
    void operator()(lp_interval_assignment_t* a) const noexcept {
        if (a) lp_interval_assignment_delete(a);
    }
};
using LpIntervalAssignPtr = std::unique_ptr<lp_interval_assignment_t, LpIntervalAssignDeleter>;

struct LpVarDbDeleter {
    void operator()(lp_variable_db_t* db) const noexcept {
        if (db) lp_variable_db_detach(db);
    }
};
using LpVarDbPtr = std::unique_ptr<lp_variable_db_t, LpVarDbDeleter>;

struct LpVarOrderDeleter {
    void operator()(lp_variable_order_t* o) const noexcept {
        if (o) lp_variable_order_detach(o);
    }
};
using LpVarOrderPtr = std::unique_ptr<lp_variable_order_t, LpVarOrderDeleter>;

struct LpPolyCtxDeleter {
    void operator()(lp_polynomial_context_t* c) const noexcept {
        if (c) lp_polynomial_context_detach(c);
    }
};
using LpPolyCtxPtr = std::unique_ptr<lp_polynomial_context_t, LpPolyCtxDeleter>;

// === Stack RAII wrappers for LibPoly value-type structs ===

class LpValue {
public:
    LpValue() noexcept { lp_value_construct_none(&v_); }
    static LpValue zero() noexcept {
        LpValue res;
        lp_value_assign_zero(&res.v_);
        return res;
    }
    explicit LpValue(const lp_value_t& src) { lp_value_construct_copy(&v_, &src); }
    ~LpValue() noexcept { lp_value_destruct(&v_); }

    LpValue(const LpValue&) = delete;
    LpValue& operator=(const LpValue&) = delete;
    LpValue(LpValue&& o) noexcept {
        lp_value_construct_none(&v_);
        lp_value_swap(&v_, &o.v_);
    }
    LpValue& operator=(LpValue&& o) noexcept {
        if (this != &o) {
            lp_value_swap(&v_, &o.v_);
        }
        return *this;
    }

    lp_value_t* ptr() noexcept { return &v_; }
    const lp_value_t* ptr() const noexcept { return &v_; }
    lp_value_t& ref() noexcept { return v_; }
    const lp_value_t& ref() const noexcept { return v_; }

private:
    lp_value_t v_{};
};

class LpInterval {
public:
    LpInterval() noexcept { lp_interval_construct_full(&iv_); }
    explicit LpInterval(const lp_value_t* pt) { lp_interval_construct_point(&iv_, pt); }
    LpInterval(const lp_value_t* a, int a_open, const lp_value_t* b, int b_open) {
        lp_interval_construct(&iv_, a, a_open, b, b_open);
    }
    ~LpInterval() noexcept { lp_interval_destruct(&iv_); }

    LpInterval(const LpInterval&) = delete;
    LpInterval& operator=(const LpInterval&) = delete;

    lp_interval_t* ptr() noexcept { return &iv_; }
    const lp_interval_t* ptr() const noexcept { return &iv_; }
    lp_interval_t& ref() noexcept { return iv_; }
    const lp_interval_t& ref() const noexcept { return iv_; }

private:
    lp_interval_t iv_{};
};

class LpInteger {
public:
    LpInteger() { lp_integer_construct(&z_); }
    ~LpInteger() noexcept { lp_integer_destruct(&z_); }

    LpInteger(const LpInteger&) = delete;
    LpInteger& operator=(const LpInteger&) = delete;

    lp_integer_t* ptr() noexcept { return &z_; }
    const lp_integer_t* ptr() const noexcept { return &z_; }
    lp_integer_t& ref() noexcept { return z_; }
    const lp_integer_t& ref() const noexcept { return z_; }

private:
    lp_integer_t z_{};
};

class LpRational {
public:
    LpRational() { lp_rational_construct(&q_); }
    ~LpRational() noexcept { lp_rational_destruct(&q_); }

    LpRational(const LpRational&) = delete;
    LpRational& operator=(const LpRational&) = delete;

    lp_rational_t* ptr() noexcept { return &q_; }
    const lp_rational_t* ptr() const noexcept { return &q_; }
    lp_rational_t& ref() noexcept { return q_; }
    const lp_rational_t& ref() const noexcept { return q_; }

private:
    lp_rational_t q_{};
};

class LpMonomial {
public:
    explicit LpMonomial(const lp_polynomial_context_t* ctx) { lp_monomial_construct(ctx, &m_); }
    ~LpMonomial() noexcept { lp_monomial_destruct(&m_); }

    LpMonomial(const LpMonomial&) = delete;
    LpMonomial& operator=(const LpMonomial&) = delete;

    lp_monomial_t* ptr() noexcept { return &m_; }
    const lp_monomial_t* ptr() const noexcept { return &m_; }
    lp_monomial_t& ref() noexcept { return m_; }
    const lp_monomial_t& ref() const noexcept { return m_; }

private:
    lp_monomial_t m_{};
};

class LpVarList {
public:
    LpVarList() { lp_variable_list_construct(&list_); }
    ~LpVarList() noexcept { lp_variable_list_destruct(&list_); }

    LpVarList(const LpVarList&) = delete;
    LpVarList& operator=(const LpVarList&) = delete;

    lp_variable_list_t* ptr() noexcept { return &list_; }
    const lp_variable_list_t* ptr() const noexcept { return &list_; }
    lp_variable_list_t& ref() noexcept { return list_; }
    const lp_variable_list_t& ref() const noexcept { return list_; }

private:
    lp_variable_list_t list_{};
};

class LpPolyHashSet {
public:
    LpPolyHashSet() { lp_polynomial_hash_set_construct(&set_); }
    ~LpPolyHashSet() noexcept { lp_polynomial_hash_set_destruct(&set_); }

    LpPolyHashSet(const LpPolyHashSet&) = delete;
    LpPolyHashSet& operator=(const LpPolyHashSet&) = delete;

    lp_polynomial_hash_set_t* ptr() noexcept { return &set_; }
    const lp_polynomial_hash_set_t* ptr() const noexcept { return &set_; }
    lp_polynomial_hash_set_t& ref() noexcept { return set_; }
    const lp_polynomial_hash_set_t& ref() const noexcept { return set_; }

private:
    lp_polynomial_hash_set_t set_{};
};

} // namespace helix::mcsat
