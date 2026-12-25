#include "test_helpers.hpp"

#include "exists_forall/ef_solver.hpp"
#include "logic/print_term.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/theory.hpp"
#include "model/mbp/mbp.hpp"

#include <array>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

using namespace helix;
using helix_test::run_smt2;
using helix_test::trim;

static int g_passed = 0;

static void test_lra_mbp() {
    Theory th;
    th.set_logic(Logics::value_of("LRA"));
    Term* x = th.term(th.declare_fun("x", {}, th.real_sort()));
    Term* y = th.term(th.declare_fun("y", {}, th.real_sort()));
    Sort* r2[2] = {th.real_sort(), th.real_sort()};
    auto* lt_f = th.get_function(smtlib::LT, r2);
    auto* gt_f = th.get_function(smtlib::GT, r2);
    auto* plus_f = th.get_function(smtlib::PLUS, r2);
    auto* mul_f = th.get_function(smtlib::MUL, r2);
    std::vector<Term*> lits = {
        th.term(lt_f, x, y),
        th.term(lt_f, y, th.term(plus_f, x, th.constant(Rational::value_of(2, 1), th.real_sort()))),
        th.term(gt_f, y, th.constant(Rational::zero(), th.real_sort())),
        th.term(lt_f, y, th.constant(Rational::value_of(5, 1), th.real_sort())),
        th.term(gt_f, th.term(mul_f, th.constant(Rational::value_of(2, 1), th.real_sort()), y), x),
    };
    auto eval = [&](Term* t) -> Term* {
        if (t == x) return th.constant(Rational::value_of(1, 1), th.real_sort());
        if (t == y) return th.constant(Rational::value_of(2, 1), th.real_sort());
        if (t->is_constant()) return t;
        return th.constant(Rational::zero(), t->sort());
    };
    std::vector<Term*> out_lits;
    CHECK(mbp::project_lra_cube(th, eval, lits, {y}, out_lits));
    CHECK(!out_lits.empty());

    std::ostringstream chk;
    chk << "(set-logic LRA)\n(declare-const x Real)\n(assert (and";
    for (Term* l : out_lits) chk << " " << print_term::format_term(l, false);
    chk << "))\n";
    chk << "(assert (not (exists ((y Real)) (and (< x y) (< y (+ x 2.0)) (> y 0.0) (< y 5.0) (> (* 2.0 y) x)))))\n";
    chk << "(check-sat)\n";
    CHECK(trim(run_smt2(chk.str(), {{":ef-solver", "off"}})) == "unsat");

    std::cout << "[PASS] test_lra_mbp\n";
    ++g_passed;
}

static void test_lia_mbp() {
    Theory th;
    th.set_logic(Logics::value_of("LIA"));
    Term* x = th.term(th.declare_fun("x", {}, th.int_sort()));
    Term* y = th.term(th.declare_fun("y", {}, th.int_sort()));
    Sort* i2[2] = {th.int_sort(), th.int_sort()};
    Sort* i1[1] = {th.int_sort()};
    std::string_view d2[1] = {"2"};
    auto* div2_f = th.get_function_with_result(smtlib::DIVISIBLE, d2, th.bool_sort(), i1);
    std::vector<Term*> lits = {
        th.term(th.get_function(smtlib::LEQ, i2), x, y),
        th.term(th.get_function(smtlib::LEQ, i2), y, th.term(th.get_function(smtlib::PLUS, i2), x, th.numeral(3, th.int_sort()))),
        th.term(div2_f, y),
    };
    auto eval = [&](Term* t) -> Term* {
        if (t == x) return th.numeral(1, th.int_sort());
        if (t == y) return th.numeral(2, th.int_sort());
        if (t->is_constant()) return t;
        return th.numeral(0, th.int_sort());
    };
    std::vector<Term*> out_lits;
    CHECK(mbp::project_lia_cube(th, eval, lits, {y}, out_lits));
    std::ostringstream chk_sat;
    chk_sat << "(set-logic LIA)\n(declare-const x Int)\n(assert (= x 1))\n";
    for (Term* l : out_lits) chk_sat << "(assert " << print_term::format_term(l, false) << ")\n";
    chk_sat << "(check-sat)\n";
    CHECK(trim(run_smt2(chk_sat.str())) == "sat");

    std::cout << "[PASS] test_lia_mbp\n";
    ++g_passed;
}

static void test_ef_solver() {
    const std::string ef_lra_sat = R"(
        (set-logic LRA)
        (set-option :produce-models true)
        (declare-const x Real)
        (assert (<= 0.0 x)) (assert (<= x 10.0))
        (assert (forall ((y Real)) (=> (and (<= 0.0 y) (<= y 5.0)) (>= x y))))
        (check-sat)
        (get-value (x))
    )";
    std::string r_def = run_smt2(ef_lra_sat, {{":ef-solver", "on"}, {":ef-gen-mode", "proj"}, {":model-check-mode", "true"}});
    CHECK(r_def.find("sat") != std::string::npos && r_def.find("unsat") == std::string::npos);
    CHECK(r_def.find("ERROR") == std::string::npos && r_def.find("(error") == std::string::npos);
    std::string r_wide = run_smt2(ef_lra_sat, {{":ef-solver", "on"}, {":ef-gen-mode", "proj-wide"}, {":model-check-mode", "true"}});
    CHECK(r_wide.find("sat") != std::string::npos && r_wide.find("unsat") == std::string::npos);
    CHECK(r_wide.find("ERROR") == std::string::npos && r_wide.find("(error") == std::string::npos);

    const std::string ef_lra_unsat = R"(
        (set-logic LRA)
        (declare-const x Real)
        (assert (<= 0.0 x)) (assert (<= x 4.0))
        (assert (forall ((y Real)) (=> (and (<= 0.0 y) (<= y 5.0)) (>= x y))))
        (check-sat)
    )";
    CHECK(trim(run_smt2(ef_lra_unsat, {{":ef-solver", "on"}, {":ef-gen-mode", "proj"}})) == "unsat");
    CHECK(trim(run_smt2(ef_lra_unsat, {{":ef-solver", "on"}, {":ef-gen-mode", "subst"}})) == "unsat");

    const std::string ef_lia_sat = R"(
        (set-logic LIA)
        (set-option :produce-models true)
        (declare-const x Int)
        (assert (<= x 6))
        (assert (forall ((y Int)) (=> (and (<= 0 y) (<= y 3)) (>= (+ x y) 5))))
        (check-sat)
    )";
    CHECK(trim(run_smt2(ef_lia_sat, {{":ef-solver", "on"}, {":ef-gen-mode", "proj"}, {":model-check-mode", "true"}})) == "sat");

    // Direct check_assertions verification on EfSolver (valid SAT passes, missing snapshot fails).
    {
        DefaultLogger log;
        log.set_loglevel(LogProxy::LOGLEVEL_OFF);
        Theory th;
        th.set_logic(Logics::value_of("LIA"));
        Term* x = th.term(th.declare_fun("x", {}, th.int_sort()));
        TermVariable* y = th.create_term_variable("y", th.int_sort());
        Sort* i2[2] = {th.int_sort(), th.int_sort()};
        Term* c_hi = th.term(th.get_function(smtlib::LEQ, i2), x, th.numeral(6));
        Term* y_lo = th.term(th.get_function(smtlib::LEQ, i2), th.numeral(0), y);
        Term* y_hi = th.term(th.get_function(smtlib::LEQ, i2), y, th.numeral(3));
        Term* xy = th.term(th.get_function(smtlib::PLUS, i2), x, y);
        Term* body = th.mk_implies(th.mk_and(y_lo, y_hi), th.term(th.get_function(smtlib::GEQ, i2), xy, th.numeral(5)));
        std::array<TermVariable*, 1> yvars{y};
        Term* fa = th.forall(yvars, body);
        std::vector<Term*> as{c_hi, fa};
        ef::EfSolver ef(th, log);
        std::string err;
        CHECK(!ef.check_assertions(as, err));
        CHECK(ef.solve(as, "proj") == ef::EfResult::SAT);
        CHECK(ef.check_assertions(as, err));
    }

    std::cout << "[PASS] test_ef_solver\n";
    ++g_passed;
}

// =========================================================================
// Multi-Theory MBP Tests: Array MBP, Datatype MBP, BitVec MBP, Staged Gen
// =========================================================================

static bool term_contains_symbol(const Term* root, const Term* target) {
    if (!root || !target) return false;
    std::vector<const Term*> stk{root};
    while (!stk.empty()) {
        const Term* t = stk.back();
        stk.pop_back();
        if (!t) continue;
        if (t == target) return true;
        if (t->is_annotated()) stk.push_back(t->as_annot()->subterm());
        else if (t->is_let()) {
            for (Term* v : t->as_let()->values()) stk.push_back(v);
            stk.push_back(t->as_let()->subterm());
        } else if (t->is_application()) {
            for (Term* p : t->as_app()->parameters()) stk.push_back(p);
        }
    }
    return false;
}

static std::string format_cube_conj(const std::vector<Term*>& lits) {
    if (lits.empty()) return "true";
    if (lits.size() == 1) return print_term::format_term(lits[0], false);
    std::ostringstream oss;
    oss << "(and";
    for (Term* l : lits) oss << " " << print_term::format_term(l, false);
    oss << ")";
    return oss.str();
}

static void test_array_mbp() {
    // 1. Read-over-write with both i = j and i != j splits, store elimination, const array
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        Sort* is = th.int_sort();
        Sort* as = th.get_array_sort(is, is);
        Sort* i2[2] = {is, is};

        Term* a = th.term(th.declare_fun("a", {}, as));
        Term* a_next = th.term(th.declare_fun("a_next", {}, as));
        Term* i = th.term(th.declare_fun("i", {}, is));
        Term* j = th.term(th.declare_fun("j", {}, is));
        Term* v = th.term(th.declare_fun("v", {}, is));
        Term* x = th.term(th.declare_fun("x", {}, is));

        auto* sel_f = th.get_select_fun(as);
        auto* sto_f = th.get_store_fun(as);
        auto* gt_f = th.get_function(smtlib::GT, i2);

        // Cube: a_next = (store a i v) /\ (select a_next j) = x /\ x > 0
        std::vector<Term*> lits = {
            th.mk_eq(a_next, th.term(sto_f, a, i, v)),
            th.mk_eq(th.term(sel_f, a_next, j), x),
            th.term(gt_f, x, th.numeral(0, is)),
        };

        // Case A: M(i) == M(j) == 3, M(v) == M(x) == 7 -> eliminates a_next to (i = j /\ v = x /\ x > 0)
        Term* base_a = th.term(th.get_const_array_fun(as), th.numeral(1, is));
        Term* val_anext = th.term(sto_f, base_a, th.numeral(3, is), th.numeral(7, is));
        auto eval_eq = [&](Term* t) -> Term* {
            if (t == a) return base_a;
            if (t == a_next) return val_anext;
            if (t == i || t == j) return th.numeral(3, is);
            if (t == v || t == x) return th.numeral(7, is);
            return t;
        };
        std::vector<Term*> out_eq;
        CHECK(mbp::project_array_cube(th, eval_eq, lits, {a_next}, out_eq));
        for (Term* l : out_eq) CHECK(!term_contains_symbol(l, a_next));
        // Check M |= proj and proj => exists a_next. cube
        std::string proj_s = format_cube_conj(out_eq);
        {
            std::ostringstream smt;
            smt << "(set-logic ALL)\n"
                << "(declare-const a (Array Int Int))\n"
                << "(declare-const i Int) (declare-const j Int) (declare-const v Int) (declare-const x Int)\n"
                << "(assert (= i 3)) (assert (= j 3)) (assert (= v 7)) (assert (= x 7))\n"
                << "(assert (= a ((as const (Array Int Int)) 1)))\n"
                << "(assert " << proj_s << ")\n(check-sat)\n";
            CHECK(trim(run_smt2(smt.str())) == "sat");
        }
        {
            // Since a_next = (store a i v), proj => (= (select (store a i v) j) x) /\ (> x 0)
            std::ostringstream smt;
            smt << "(set-logic ALL)\n"
                << "(declare-const a (Array Int Int))\n"
                << "(declare-const i Int) (declare-const j Int) (declare-const v Int) (declare-const x Int)\n"
                << "(assert " << proj_s << ")\n"
                << "(assert (not (and (= (select (store a i v) j) x) (> x 0))))\n(check-sat)\n";
            CHECK(trim(run_smt2(smt.str())) == "unsat");
        }

        // Case B: M(i) == 3, M(j) == 5, M(v) == 7, M(x) == 1 -> eliminates a_next (i != j split)
        auto eval_neq = [&](Term* t) -> Term* {
            if (t == a) return base_a;
            if (t == a_next) return val_anext;
            if (t == i) return th.numeral(3, is);
            if (t == j) return th.numeral(5, is);
            if (t == v) return th.numeral(7, is);
            if (t == x) return th.numeral(1, is);
            return t;
        };
        std::vector<Term*> out_neq;
        CHECK(mbp::project_array_cube(th, eval_neq, lits, {a_next}, out_neq));
        for (Term* l : out_neq) CHECK(!term_contains_symbol(l, a_next));
        std::string proj_neq = format_cube_conj(out_neq);
        {
            std::ostringstream smt;
            smt << "(set-logic ALL)\n"
                << "(declare-const a (Array Int Int))\n"
                << "(declare-const i Int) (declare-const j Int) (declare-const v Int) (declare-const x Int)\n"
                << "(assert " << proj_neq << ")\n"
                << "(assert (not (and (= (select (store a i v) j) x) (> x 0))))\n(check-sat)\n";
            CHECK(trim(run_smt2(smt.str())) == "unsat");
        }
    }

    // 2. Ackermann / index-equality projection & store-chain inversion
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        Sort* is = th.int_sort();
        Sort* as = th.get_array_sort(is, is);
        auto* sel_f = th.get_select_fun(as);
        auto* sto_f = th.get_store_fun(as);

        Term* a = th.term(th.declare_fun("a", {}, as));
        Term* b = th.term(th.declare_fun("b", {}, as));
        Term* i = th.term(th.declare_fun("i", {}, is));
        Term* j = th.term(th.declare_fun("j", {}, is));
        Term* x = th.term(th.declare_fun("x", {}, is));
        Term* y = th.term(th.declare_fun("y", {}, is));

        // 2a. Ackermann same-index class: M(i) == M(j) == 2, M(x) == M(y) == 9 -> projects `a` to (= x y)
        std::vector<Term*> ack_lits = {
            th.mk_eq(th.term(sel_f, a, i), x),
            th.mk_eq(th.term(sel_f, a, j), y),
        };
        Term* arr_m = th.term(th.get_const_array_fun(as), th.numeral(9, is));
        auto eval_same = [&](Term* t) -> Term* {
            if (t == a) return arr_m;
            if (t == i || t == j) return th.numeral(2, is);
            if (t == x || t == y) return th.numeral(9, is);
            return t;
        };
        std::vector<Term*> out_same;
        CHECK(mbp::project_array_cube(th, eval_same, ack_lits, {a}, out_same));
        for (Term* l : out_same) CHECK(!term_contains_symbol(l, a));
        std::string psame = format_cube_conj(out_same);
        // Verify: proj => (x = y) (which guarantees witness a = const(x))
        {
            std::ostringstream smt;
            smt << "(set-logic ALL)\n"
                << "(declare-const i Int) (declare-const j Int) (declare-const x Int) (declare-const y Int)\n"
                << "(assert " << psame << ")\n"
                << "(assert (not (= x y)))\n(check-sat)\n";
            CHECK(trim(run_smt2(smt.str())) == "unsat");
        }

        // 2b. Ackermann distinct-index classes: M(i) == 1, M(j) == 2, M(x) == 10, M(y) == 20 -> (not (= i j))
        Term* arr_m2 = th.term(sto_f, th.term(th.get_const_array_fun(as), th.numeral(20, is)),
                               th.numeral(1, is), th.numeral(10, is));
        auto eval_diff = [&](Term* t) -> Term* {
            if (t == a) return arr_m2;
            if (t == i) return th.numeral(1, is);
            if (t == j) return th.numeral(2, is);
            if (t == x) return th.numeral(10, is);
            if (t == y) return th.numeral(20, is);
            return t;
        };
        std::vector<Term*> out_diff;
        CHECK(mbp::project_array_cube(th, eval_diff, ack_lits, {a}, out_diff));
        for (Term* l : out_diff) CHECK(!term_contains_symbol(l, a));
        std::string pdiff = format_cube_conj(out_diff);
        {
            std::ostringstream smt;
            smt << "(set-logic ALL)\n"
                << "(declare-const i Int) (declare-const j Int) (declare-const x Int) (declare-const y Int)\n"
                << "(assert " << pdiff << ")\n"
                << "(assert (= i j))\n(check-sat)\n";
            CHECK(trim(run_smt2(smt.str())) == "unsat");
        }

        // 2c. Store-chain inversion: (= (store a i x) b) /\ (= (select a j) y), eliminate `a` keeping `b`
        std::vector<Term*> inv_lits = {
            th.mk_eq(th.term(sto_f, a, i, x), b),
            th.mk_eq(th.term(sel_f, a, j), y),
        };
        Term* arr_b = th.term(sto_f, arr_m2, th.numeral(1, is), th.numeral(42, is));
        auto eval_inv = [&](Term* t) -> Term* {
            if (t == a) return arr_m2;
            if (t == b) return arr_b;
            if (t == i) return th.numeral(1, is);
            if (t == j) return th.numeral(2, is);
            if (t == x) return th.numeral(42, is);
            if (t == y) return th.numeral(20, is);
            return t;
        };
        std::vector<Term*> out_inv;
        CHECK(mbp::project_array_cube(th, eval_inv, inv_lits, {a}, out_inv));
        for (Term* l : out_inv) CHECK(!term_contains_symbol(l, a));
        std::string pinv = format_cube_conj(out_inv);
        // Verify: M |= proj AND proj => (select b i = x /\ i != j /\ select b j = y)
        {
            std::ostringstream smt;
            smt << "(set-logic ALL)\n"
                << "(declare-const b (Array Int Int)) (declare-const i Int) (declare-const j Int)\n"
                << "(declare-const x Int) (declare-const y Int)\n"
                << "(assert " << pinv << ")\n"
                << "(assert (not (and (= (select b i) x) (distinct i j) (= (select b j) y))))\n(check-sat)\n";
            CHECK(trim(run_smt2(smt.str())) == "unsat");
        }

        // 2d. Const array elimination: (= a (const x)) /\ (= (select a i) y) -> (= x y)
        std::vector<Term*> const_lits = {
            th.mk_eq(a, th.term(th.get_const_array_fun(as), x)),
            th.mk_eq(th.term(sel_f, a, i), y),
        };
        auto eval_c = [&](Term* t) -> Term* {
            if (t == a) return arr_m;
            if (t == i) return th.numeral(0, is);
            if (t == x || t == y) return th.numeral(9, is);
            return t;
        };
        std::vector<Term*> out_c;
        CHECK(mbp::project_array_cube(th, eval_c, const_lits, {a}, out_c));
        for (Term* l : out_c) CHECK(!term_contains_symbol(l, a));
        {
            std::ostringstream smt;
            smt << "(set-logic ALL)\n(declare-const i Int) (declare-const x Int) (declare-const y Int)\n"
                << "(assert " << format_cube_conj(out_c) << ")\n"
                << "(assert (not (= x y)))\n(check-sat)\n";
            CHECK(trim(run_smt2(smt.str())) == "unsat");
        }
        // 2e. Nested array `(Array Int (Array Int Int))` projection
        Sort* aas = th.get_array_sort(is, as);
        Term* m = th.term(th.declare_fun("m", {}, aas));
        auto* sel_m = th.get_select_fun(aas);
        std::vector<Term*> nest_lits = {
            th.mk_eq(th.term(sel_f, th.term(sel_m, m, i), j), x),
            th.mk_eq(th.term(sel_f, th.term(sel_m, m, i), j), y),
        };
        Term* m_val = th.term(th.get_const_array_fun(aas), arr_m);
        auto eval_n = [&](Term* t) -> Term* {
            if (t == m) return m_val;
            if (t == i || t == j) return th.numeral(0, is);
            if (t == x || t == y) return th.numeral(9, is);
            return t;
        };
        std::vector<Term*> out_n;
        CHECK(mbp::project_array_cube(th, eval_n, nest_lits, {m}, out_n));
        for (Term* l : out_n) CHECK(!term_contains_symbol(l, m));
        {
            std::ostringstream smt;
            smt << "(set-logic ALL)\n(declare-const i Int) (declare-const j Int) (declare-const x Int) (declare-const y Int)\n"
                << "(assert " << format_cube_conj(out_n) << ")\n"
                << "(assert (not (= x y)))\n(check-sat)\n";
            CHECK(trim(run_smt2(smt.str())) == "unsat");
        }
    }

    std::cout << "[PASS] test_array_mbp\n";
    ++g_passed;
}

static void test_dt_mbp() {
    Theory th;
    th.set_logic(Logics::all_logic());
    Sort* is = th.int_sort();
    Sort* i2[2] = {is, is};

    // Declare recursive List(Int): nil | cons(head: Int, tail: List)
    SortSymbol* list_sym = th.declare_datatype_symbol("List", 0);
    Sort* list_s = th.get_sort(list_sym, {}, {});
    std::vector<DataTypeConstructor> ctors(2);
    ctors[0].name = "nil";
    ctors[1].name = "cons";
    ctors[1].selectors = {"head", "tail"};
    ctors[1].selector_sorts = {is, list_s};
    th.register_datatype_constructors(list_sym, {}, std::move(ctors));

    FunctionSymbol* nil_fn = th.instantiate_dt_constructor(list_sym, 0, {});
    FunctionSymbol* cons_fn = th.instantiate_dt_constructor(list_sym, 1, {});
    FunctionSymbol* head_fn = th.instantiate_dt_selector(list_sym, 1, 0, {});
    FunctionSymbol* tail_fn = th.instantiate_dt_selector(list_sym, 1, 1, {});
    FunctionSymbol* is_nil_fn = th.instantiate_dt_tester(list_sym, "nil", list_s);
    FunctionSymbol* is_cons_fn = th.instantiate_dt_tester(list_sym, "cons", list_s);

    Term* v = th.term(th.declare_fun("v", {}, list_s));
    Term* l = th.term(th.declare_fun("l", {}, list_s));
    Term* x = th.term(th.declare_fun("x", {}, is));
    Term* y = th.term(th.declare_fun("y", {}, is));
    Term* nil_t = th.term(nil_fn);

    // 1. Constructor decomposition: (= (cons x v) l) /\ (> x 0) eliminating `v`
    {
        std::vector<Term*> lits = {
            th.mk_eq(th.term(cons_fn, x, v), l),
            th.term(th.get_function(smtlib::GT, i2), x, th.numeral(0, is)),
        };
        Term* l_val = th.term(cons_fn, th.numeral(5, is), nil_t);
        auto eval = [&](Term* t) -> Term* {
            if (t == v) return nil_t;
            if (t == l) return l_val;
            if (t == x) return th.numeral(5, is);
            return t;
        };
        std::vector<Term*> out;
        CHECK(mbp::project_dt_cube(th, eval, lits, {v}, out));
        for (Term* lit : out) CHECK(!term_contains_symbol(lit, v));
        std::string ps = format_cube_conj(out);
        // Check: proj => ((_ is cons) l) /\ (= x (head l)) /\ (> x 0)
        std::ostringstream smt;
        smt << "(set-logic ALL)\n"
            << "(declare-datatypes ((List 0)) (((nil) (cons (head Int) (tail List)))))\n"
            << "(declare-const l List) (declare-const x Int)\n"
            << "(assert " << ps << ")\n"
            << "(assert (not (and ((_ is cons) l) (= (cons x (tail l)) l) (> x 0))))\n(check-sat)\n";
        CHECK(trim(run_smt2(smt.str())) == "unsat");
    }

    // 2. 2-level recursive constructor expansion:
    //    is-cons(v) /\ head(v) = x /\ is-cons(tail(v)) /\ head(tail(v)) = y /\ head(v) < head(tail(v))
    {
        std::vector<Term*> lits = {
            th.term(is_cons_fn, v),
            th.mk_eq(th.term(head_fn, v), x),
            th.term(is_cons_fn, th.term(tail_fn, v)),
            th.mk_eq(th.term(head_fn, th.term(tail_fn, v)), y),
            th.term(th.get_function(smtlib::LT, i2), th.term(head_fn, v), th.term(head_fn, th.term(tail_fn, v))),
        };
        Term* v_val = th.term(cons_fn, th.numeral(2, is), th.term(cons_fn, th.numeral(7, is), nil_t));
        auto eval = [&](Term* t) -> Term* {
            if (t == v) return v_val;
            if (t == x) return th.numeral(2, is);
            if (t == y) return th.numeral(7, is);
            return t;
        };
        std::vector<Term*> out;
        CHECK(mbp::project_dt_cube(th, eval, lits, {v}, out));
        for (Term* lit : out) CHECK(!term_contains_symbol(lit, v));
        std::string ps = format_cube_conj(out);
        // Must preserve x < y!
        std::ostringstream smt;
        smt << "(set-logic ALL)\n(declare-const x Int) (declare-const y Int)\n"
            << "(assert " << ps << ")\n(assert (not (< x y)))\n(check-sat)\n";
        CHECK(trim(run_smt2(smt.str())) == "unsat");
    }

    // 3. Constructor disequality: (not (= v l)) /\ ((_ is nil) v) with M(l) = cons(3, nil)
    {
        std::vector<Term*> lits = {
            th.mk_not(th.mk_eq(v, l)),
            th.term(is_nil_fn, v),
        };
        Term* l_val = th.term(cons_fn, th.numeral(3, is), nil_t);
        auto eval = [&](Term* t) -> Term* {
            if (t == v) return nil_t;
            if (t == l) return l_val;
            return t;
        };
        std::vector<Term*> out;
        CHECK(mbp::project_dt_cube(th, eval, lits, {v}, out));
        for (Term* lit : out) CHECK(!term_contains_symbol(lit, v));
        std::string ps = format_cube_conj(out);
        // Must imply (not (= nil l))!
        std::ostringstream smt;
        smt << "(set-logic ALL)\n"
            << "(declare-datatypes ((List 0)) (((nil) (cons (head Int) (tail List)))))\n"
            << "(declare-const l List)\n"
            << "(assert " << ps << ")\n(assert (= l nil))\n(check-sat)\n";
        CHECK(trim(run_smt2(smt.str())) == "unsat");
    }

    std::cout << "[PASS] test_dt_mbp\n";
    ++g_passed;
}

static void test_bv_mbp() {
    Theory th;
    th.set_logic(Logics::all_logic());
    Sort* bv8 = th.get_bitvec_sort(8);
    Sort* bv4 = th.get_bitvec_sort(4);
    Sort* s1[1] = {bv8};
    Sort* s2[2] = {bv8, bv8};
    Sort* s2_4[2] = {bv4, bv4};

    Term* v = th.term(th.declare_fun("v", {}, bv8));
    Term* x = th.term(th.declare_fun("x", {}, bv8));
    Term* y = th.term(th.declare_fun("y", {}, bv8));
    Term* z = th.term(th.declare_fun("z", {}, bv8));
    Term* hi = th.term(th.declare_fun("hi", {}, bv4));
    Term* lo = th.term(th.declare_fun("lo", {}, bv4));
    Term* s = th.term(th.declare_fun("s", {}, bv4));

    // 1. Word-level bvnot / bvadd inversion: (= (bvnot (bvadd v x)) y) /\ (bvult v z)
    {
        Term* lhs = th.term(th.get_function(smtlib::BVNOT, s1),
                            th.term(th.get_function(smtlib::BVADD, s2), v, x));
        std::vector<Term*> lits = {
            th.mk_eq(lhs, y),
            th.term(th.get_function(smtlib::BVULT, s2), v, z),
        };
        // M(v)=5, M(x)=3 => v+x=8, ~8 = 247, M(z)=20
        auto eval = [&](Term* t) -> Term* {
            if (t == v) return th.bitvec_const(BigInt(5), 8);
            if (t == x) return th.bitvec_const(BigInt(3), 8);
            if (t == y) return th.bitvec_const(BigInt(247), 8);
            if (t == z) return th.bitvec_const(BigInt(20), 8);
            return t;
        };
        std::vector<Term*> out;
        CHECK(mbp::project_bv_cube(th, eval, lits, {v}, out));
        for (Term* lit : out) CHECK(!term_contains_symbol(lit, v));
        std::string ps = format_cube_conj(out);
        // Verify exact soundness: proj => (bvult (bvsub (bvnot y) x) z)
        std::ostringstream smt;
        smt << "(set-logic QF_BV)\n"
            << "(declare-const x (_ BitVec 8)) (declare-const y (_ BitVec 8)) (declare-const z (_ BitVec 8))\n"
            << "(assert " << ps << ")\n"
            << "(assert (not (bvult (bvsub (bvnot y) x) z)))\n(check-sat)\n";
        CHECK(trim(run_smt2(smt.str())) == "unsat");
    }

    // 2. extract / concat inversion: (= (extract 7 4 v) hi) /\ (= (extract 3 0 v) lo) /\ (= (bvadd (extract 7 4 v) (extract 3 0 v)) s)
    {
        std::array<std::string_view, 2> i_hi{"7", "4"};
        std::array<std::string_view, 2> i_lo{"3", "0"};
        Term* ex_hi = th.term(th.get_function_with_result(smtlib::EXTRACT, i_hi, nullptr, s1), v);
        Term* ex_lo = th.term(th.get_function_with_result(smtlib::EXTRACT, i_lo, nullptr, s1), v);
        std::vector<Term*> lits = {
            th.mk_eq(ex_hi, hi),
            th.mk_eq(ex_lo, lo),
            th.mk_eq(th.term(th.get_function(smtlib::BVADD, s2_4), ex_hi, ex_lo), s),
        };
        auto eval = [&](Term* t) -> Term* {
            if (t == v) return th.bitvec_const(BigInt(0x35), 8);
            if (t == hi) return th.bitvec_const(BigInt(3), 4);
            if (t == lo) return th.bitvec_const(BigInt(5), 4);
            if (t == s) return th.bitvec_const(BigInt(8), 4);
            return t;
        };
        std::vector<Term*> out;
        CHECK(mbp::project_bv_cube(th, eval, lits, {v}, out));
        for (Term* lit : out) CHECK(!term_contains_symbol(lit, v));
        std::string ps = format_cube_conj(out);
        std::ostringstream smt;
        smt << "(set-logic QF_BV)\n"
            << "(declare-const hi (_ BitVec 4)) (declare-const lo (_ BitVec 4)) (declare-const s (_ BitVec 4))\n"
            << "(assert " << ps << ")\n"
            << "(assert (not (= (bvadd hi lo) s)))\n(check-sat)\n";
        CHECK(trim(run_smt2(smt.str())) == "unsat");
    }

    // 3. Unsigned bound projection: (bvult x v) /\ (bvult v y) eliminating `v`
    {
        std::vector<Term*> lits = {
            th.term(th.get_function(smtlib::BVULT, s2), x, v),
            th.term(th.get_function(smtlib::BVULT, s2), v, y),
        };
        auto eval = [&](Term* t) -> Term* {
            if (t == x) return th.bitvec_const(BigInt(2), 8);
            if (t == v) return th.bitvec_const(BigInt(5), 8);
            if (t == y) return th.bitvec_const(BigInt(10), 8);
            return t;
        };
        std::vector<Term*> out;
        CHECK(mbp::project_bv_cube(th, eval, lits, {v}, out));
        for (Term* lit : out) CHECK(!term_contains_symbol(lit, v));
        std::string ps = format_cube_conj(out);
        // Check: M |= proj AND proj => (bvult x (bvadd x #x01)) /\ (bvult (bvadd x #x01) y)
        std::ostringstream smt;
        smt << "(set-logic QF_BV)\n"
            << "(declare-const x (_ BitVec 8)) (declare-const y (_ BitVec 8))\n"
            << "(assert " << ps << ")\n"
            << "(assert (not (and (bvult x (bvadd x #x01)) (bvult (bvadd x #x01) y))))\n(check-sat)\n";
        CHECK(trim(run_smt2(smt.str())) == "unsat");
    }

    // 4. Nonlinear bitwise fallback: (= (bvand v x) y) /\ (bvult v z)
    {
        std::vector<Term*> lits = {
            th.mk_eq(th.term(th.get_function(smtlib::BVAND, s2), v, x), y),
            th.term(th.get_function(smtlib::BVULT, s2), v, z),
        };
        auto eval = [&](Term* t) -> Term* {
            if (t == v) return th.bitvec_const(BigInt(0x0f), 8);
            if (t == x) return th.bitvec_const(BigInt(0x36), 8);
            if (t == y) return th.bitvec_const(BigInt(0x06), 8);
            if (t == z) return th.bitvec_const(BigInt(0x20), 8);
            return t;
        };
        std::vector<Term*> out;
        CHECK(mbp::project_bv_cube(th, eval, lits, {v}, out));
        for (Term* lit : out) CHECK(!term_contains_symbol(lit, v));
        std::string ps = format_cube_conj(out);
        std::ostringstream smt;
        smt << "(set-logic QF_BV)\n"
            << "(declare-const x (_ BitVec 8)) (declare-const y (_ BitVec 8)) (declare-const z (_ BitVec 8))\n"
            << "(assert " << ps << ")\n"
            << "(assert (not (and (= (bvand #x0f x) y) (bvult #x0f z))))\n(check-sat)\n";
        CHECK(trim(run_smt2(smt.str())) == "unsat");
    }

    // 5. Signed BV bound projection: (bvslt x v) /\ (bvsle v y) with M(x)=-5 (0xfb), M(v)=-1 (0xff), M(y)=3
    {
        std::vector<Term*> lits = {
            th.term(th.get_function(smtlib::BVSLT, s2), x, v),
            th.term(th.get_function(smtlib::BVSLE, s2), v, y),
        };
        auto eval = [&](Term* t) -> Term* {
            if (t == x) return th.bitvec_const(BigInt(251), 8); // -5
            if (t == v) return th.bitvec_const(BigInt(255), 8); // -1
            if (t == y) return th.bitvec_const(BigInt(3), 8);   // +3
            return t;
        };
        std::vector<Term*> out;
        CHECK(mbp::project_bv_cube(th, eval, lits, {v}, out));
        for (Term* lit : out) CHECK(!term_contains_symbol(lit, v));
        std::string ps = format_cube_conj(out);
        std::ostringstream smt;
        smt << "(set-logic QF_BV)\n"
            << "(declare-const x (_ BitVec 8)) (declare-const y (_ BitVec 8))\n"
            << "(assert " << ps << ")\n"
            << "(assert (not (and (bvslt x (bvadd x #x01)) (bvsle (bvadd x #x01) y))))\n(check-sat)\n";
        CHECK(trim(run_smt2(smt.str())) == "unsat");
    }

    // 6. Odd constant multiplier inversion: (= (bvmul #x03 v) x) /\ (bvult v z)
    {
        std::vector<Term*> lits = {
            th.mk_eq(th.term(th.get_function(smtlib::BVMUL, s2), th.bitvec_const(BigInt(3), 8), v), x),
            th.term(th.get_function(smtlib::BVULT, s2), v, z),
        };
        auto eval = [&](Term* t) -> Term* {
            if (t == v) return th.bitvec_const(BigInt(7), 8);
            if (t == x) return th.bitvec_const(BigInt(21), 8);
            if (t == z) return th.bitvec_const(BigInt(10), 8);
            return t;
        };
        std::vector<Term*> out;
        CHECK(mbp::project_bv_cube(th, eval, lits, {v}, out));
        for (Term* lit : out) CHECK(!term_contains_symbol(lit, v));
        std::string ps = format_cube_conj(out);
        // 3 * 171 = 513 = 1 (mod 256), so v = 171 * x
        std::ostringstream smt;
        smt << "(set-logic QF_BV)\n"
            << "(declare-const x (_ BitVec 8)) (declare-const z (_ BitVec 8))\n"
            << "(assert " << ps << ")\n"
            << "(assert (not (bvult (bvmul #xab x) z)))\n(check-sat)\n";
        CHECK(trim(run_smt2(smt.str())) == "unsat");
    }

    std::cout << "[PASS] test_bv_mbp\n";
    ++g_passed;
}

static void test_multitheory_generalize_model() {
    // Staged DT -> Array -> BV -> LIA projection via generalize_model(DEFAULT / PROJ_LOCAL):
    // DT Box(arr: Array Int Int, idx: Int) + BV tag + LIA offset!
    Theory th;
    th.set_logic(Logics::all_logic());
    Sort* is = th.int_sort();
    Sort* as = th.get_array_sort(is, is);
    Sort* bv8 = th.get_bitvec_sort(8);
    Sort* i2[2] = {is, is};
    Sort* bv2[2] = {bv8, bv8};

    SortSymbol* box_sym = th.declare_datatype_symbol("Box", 0);
    Sort* box_s = th.get_sort(box_sym, {}, {});
    std::vector<DataTypeConstructor> ctors(1);
    ctors[0].name = "mk_box";
    ctors[0].selectors = {"barr", "bidx"};
    ctors[0].selector_sorts = {as, is};
    th.register_datatype_constructors(box_sym, {}, std::move(ctors));

    FunctionSymbol* mk_box = th.instantiate_dt_constructor(box_sym, 0, {});
    FunctionSymbol* barr = th.instantiate_dt_selector(box_sym, 0, 0, {});
    FunctionSymbol* bidx = th.instantiate_dt_selector(box_sym, 0, 1, {});
    FunctionSymbol* sel_f = th.get_select_fun(as);
    FunctionSymbol* sto_f = th.get_store_fun(as);

    Term* bx = th.term(th.declare_fun("bx", {}, box_s));
    Term* arr_k = th.term(th.declare_fun("arr_k", {}, as));
    Term* idx_k = th.term(th.declare_fun("idx_k", {}, is));
    Term* val_k = th.term(th.declare_fun("val_k", {}, is));
    Term* tmp_i = th.term(th.declare_fun("tmp_i", {}, is));
    Term* tag_e = th.term(th.declare_fun("tag_e", {}, bv8));
    Term* tag_k = th.term(th.declare_fun("tag_k", {}, bv8));

    // Formulas:
    //   (barr bx) = (store arr_k idx_k val_k) /\ (bidx bx) = tmp_i /\ tmp_i = idx_k
    //   /\ (select (barr bx) (bidx bx)) > 0 /\ (= (bvadd tag_e #x01) tag_k)
    std::vector<Term*> formulas = {
        th.mk_eq(th.term(barr, bx), th.term(sto_f, arr_k, idx_k, val_k)),
        th.mk_eq(th.term(bidx, bx), tmp_i),
        th.mk_eq(tmp_i, idx_k),
        th.term(th.get_function(smtlib::GT, i2),
                th.term(sel_f, th.term(barr, bx), th.term(bidx, bx)), th.numeral(0, is)),
        th.mk_eq(th.term(th.get_function(smtlib::BVADD, bv2), tag_e, th.bitvec_const(BigInt(1), 8)), tag_k),
    };
    std::vector<Term*> elims = {bx, tmp_i, tag_e};

    Term* arr_kv = th.term(th.get_const_array_fun(as), th.numeral(0, is));
    Term* arr_stored = th.term(sto_f, arr_kv, th.numeral(2, is), th.numeral(9, is));
    Term* bx_v = th.term(mk_box, arr_stored, th.numeral(2, is));
    auto eval = [&](Term* t) -> Term* {
        if (t == bx) return bx_v;
        if (t == arr_k) return arr_kv;
        if (t == idx_k || t == tmp_i) return th.numeral(2, is);
        if (t == val_k) return th.numeral(9, is);
        if (t == tag_e) return th.bitvec_const(BigInt(4), 8);
        if (t == tag_k) return th.bitvec_const(BigInt(5), 8);
        return t;
    };

    Term* gen = mbp::generalize_model(th, eval, formulas, elims, mbp::GenMode::DEFAULT);
    CHECK(gen != nullptr && gen != th.false_term());
    for (Term* e : elims) CHECK(!term_contains_symbol(gen, e));
    // Must entail (> val_k 0)!
    std::ostringstream smt;
    smt << "(set-logic ALL)\n"
        << "(declare-const arr_k (Array Int Int)) (declare-const idx_k Int)\n"
        << "(declare-const val_k Int) (declare-const tag_k (_ BitVec 8))\n"
        << "(assert " << print_term::format_term(gen, false) << ")\n"
        << "(assert (not (> val_k 0)))\n(check-sat)\n";
    CHECK(trim(run_smt2(smt.str())) == "unsat");

    // Finite-domain BitVec-indexed array extensionality regression:
    // M(a) = (store (store (const 0) #b0 1) #b1 1) == (const 1) = M(b) over (_ BitVec 1)!
    {
        Sort* bv1 = th.get_bitvec_sort(1);
        Sort* bv1_arr = th.get_array_sort(bv1, is);
        Term* a = th.term(th.declare_fun("bv1_a", {}, bv1_arr));
        Term* b = th.term(th.declare_fun("bv1_b", {}, bv1_arr));
        Term* bi = th.term(th.declare_fun("bv1_i", {}, bv1));
        Term* bx_v = th.term(th.declare_fun("bv1_x", {}, is));

        auto* bv1_sto = th.get_store_fun(bv1_arr);
        auto* bv1_sel = th.get_select_fun(bv1_arr);
        auto* bv1_cst = th.get_const_array_fun(bv1_arr);

        Term* ma = th.term(bv1_sto,
                           th.term(bv1_sto, th.term(bv1_cst, th.numeral(0, is)),
                                   th.bitvec_const(BigInt(0), 1), th.numeral(1, is)),
                           th.bitvec_const(BigInt(1), 1), th.numeral(1, is));
        Term* mb = th.term(bv1_cst, th.numeral(1, is));

        auto eval_bv1 = [&](Term* t) -> Term* {
            if (t == a) return ma;
            if (t == b) return mb;
            if (t == bi) return th.bitvec_const(BigInt(0), 1);
            if (t == bx_v) return th.numeral(1, is);
            return t;
        };
        std::vector<Term*> f_bv1 = {
            th.mk_eq(a, b),
            th.mk_eq(th.term(bv1_sel, a, bi), bx_v),
        };
        std::vector<Term*> e_bv1 = {a};
        Term* g_bv1 = mbp::generalize_model(th, eval_bv1, f_bv1, e_bv1, mbp::GenMode::PROJ_LOCAL);
        CHECK(g_bv1 != nullptr && g_bv1 != th.false_term());
        CHECK(!term_contains_symbol(g_bv1, a));
        // Must hold under M and entail (= (select b bi) bx_v)!
        std::ostringstream chk;
        chk << "(set-logic ALL)\n"
            << "(declare-const bv1_b (Array (_ BitVec 1) Int))\n"
            << "(declare-const bv1_i (_ BitVec 1)) (declare-const bv1_x Int)\n"
            << "(assert " << print_term::format_term(g_bv1, false) << ")\n"
            << "(assert (not (= (select bv1_b bv1_i) bv1_x)))\n(check-sat)\n";
        CHECK(trim(run_smt2(chk.str())) == "unsat");
    }

    // Let-binding unwrapping in collect_implicant_cube / generalize_model:
    // (let ((s (+ lx ly))) (and (> s 0) (< s 10))) projected over {ly} must project symbolically
    // via Cooper LIA (to `true`), not pin `ly` to its concrete model value!
    {
        Term* lx = th.term(th.declare_fun("lx", {}, is));
        Term* ly = th.term(th.declare_fun("ly", {}, is));
        TermVariable* sv = th.create_term_variable("s", is);
        Term* s_def = th.term(th.get_function(smtlib::PLUS, i2), lx, ly);
        Term* body = th.mk_and(
            th.term(th.get_function(smtlib::GT, i2), sv, th.numeral(0, is)),
            th.term(th.get_function(smtlib::LT, i2), sv, th.numeral(10, is)));
        std::array<TermVariable*, 1> lvars{sv};
        std::array<Term*, 1> lvals{s_def};
        Term* let_f = th.let(lvars, lvals, body);
        auto eval_let = [&](Term* t) -> Term* {
            if (t == lx) return th.numeral(2, is);
            if (t == ly) return th.numeral(3, is);
            return t;
        };
        std::vector<Term*> fs{let_f};
        std::vector<Term*> es{ly};
        Term* g_let = mbp::generalize_model(th, eval_let, fs, es, mbp::GenMode::PROJ_LOCAL);
        CHECK(g_let != nullptr && g_let != th.false_term());
        CHECK(!term_contains_symbol(g_let, ly));
        // If `ly` were wrongly pinned to 3, `lx = 100` would fail; exact Cooper QE yields `true`!
        std::ostringstream chk;
        chk << "(set-logic LIA)\n(declare-const lx Int)\n(assert (= lx 100))\n"
            << "(assert " << print_term::format_term(g_let, false) << ")\n(check-sat)\n";
        CHECK(trim(run_smt2(chk.str())) == "sat");
    }

    std::cout << "[PASS] test_multitheory_generalize_model\n";
    ++g_passed;
}

int run_mbp_ef_tests() {
    test_lra_mbp();
    test_lia_mbp();
    test_ef_solver();
    test_array_mbp();
    test_dt_mbp();
    test_bv_mbp();
    test_multitheory_generalize_model();
    std::cout << "All " << g_passed << " mbp/ef tests passed!\n";
    return 0;
}
