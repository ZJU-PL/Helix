#include "test_helpers.hpp"

#include "exists_forall/ef_solver.hpp"
#include "exists_forall/qsat_solver.hpp"
#include "logic/print_term.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"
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

    // Non-nullary UFs in conditions or universal bodies must be rejected by EfSolver
    // (scalar-only model cannot represent or check UF interpretations), while pure scalar
    // UFLIA assertions still succeed cleanly.
    {
        DefaultLogger log;
        log.set_loglevel(LogProxy::LOGLEVEL_OFF);
        Theory th;
        th.set_logic(Logics::value_of("UFLIA"));
        Sort* is = th.int_sort();
        Sort* i1[1] = {is};
        Sort* i2[2] = {is, is};
        Term* k0 = th.term(th.declare_fun("k0", {}, is));
        Term* k1 = th.term(th.declare_fun("k1", {}, is));
        FunctionSymbol* fi = th.declare_fun("fi", i1, is);
        TermVariable* y = th.create_term_variable("y", is);
        std::array<TermVariable*, 1> yvars{y};

        // 1. Non-nullary UF in condition -> ef_analyze returns false, EfSolver::solve returns UNSUPPORTED.
        Term* cond_uf = th.mk_eq(th.term(fi, k1), k0);
        Term* u_pure = th.forall(yvars, th.term(th.get_function(smtlib::LEQ, i2), k0, y));
        std::vector<Term*> as_cond_uf{cond_uf, u_pure};
        ef::EfProblem prob;
        CHECK(!ef::ef_analyze(th, as_cond_uf, prob));
        ef::EfSolver ef(th, log);
        CHECK(ef.solve(as_cond_uf, "proj") == ef::EfResult::UNSUPPORTED);

        // 2. Non-nullary ground UF inside universal body -> also rejected.
        Term* u_ground_uf = th.forall(
            yvars, th.mk_or(th.term(th.get_function(smtlib::LT, i2), y, th.numeral(0)),
                            th.mk_eq(th.term(fi, k0), th.numeral(1))));
        std::vector<Term*> as_u_uf{u_ground_uf};
        CHECK(!ef::ef_analyze(th, as_u_uf, prob));
        CHECK(ef.solve(as_u_uf, "proj") == ef::EfResult::UNSUPPORTED);

        // 3. Pure scalar UFLIA formula (fi declared but unused in assertions) -> still SAT & model-checks.
        Term* c_lo = th.term(th.get_function(smtlib::LEQ, i2), k0, th.numeral(6));
        Term* y_rng = th.mk_and(
            th.term(th.get_function(smtlib::LEQ, i2), th.numeral(0), y),
            th.term(th.get_function(smtlib::LEQ, i2), y, th.numeral(3)));
        Term* u_lia = th.forall(
            yvars, th.mk_implies(y_rng,
                                 th.term(th.get_function(smtlib::GEQ, i2),
                                         th.term(th.get_function(smtlib::PLUS, i2), k0, y),
                                         th.numeral(5))));
        std::vector<Term*> as_scalar{c_lo, u_lia};
        CHECK(ef::ef_analyze(th, as_scalar, prob));
        CHECK(ef.solve(as_scalar, "proj") == ef::EfResult::SAT);
        std::string err;
        CHECK(ef.check_assertions(as_scalar, err));
    }

    // End-to-end UFLIA model-check regression (reproducer 21308)
    {
        const std::string uflia_mc = R"(
            (set-logic UFLIA)
            (set-option :produce-models true)
            (declare-const k0 Int)
            (declare-const k1 Int)
            (declare-fun fi (Int) Int)
            (declare-fun gi (Int Int) Int)
            (declare-fun Pi (Int) Bool)
            (assert (=> (Pi k0) (Pi k1)))
            (assert (= (Pi (ite (= (fi k0) k0) 3 k1)) (Pi 4)))
            (assert (not (not (= (fi k1) (ite (= k0 (+ (- 1) k0)) k1 k0)))))
            (assert (forall ((xi0 Int)) (=> (<= (- 1) (+ 1 k1)) (= k1 (- 0 k1)))))
            (assert (exists ((xi0 Int)) (> (ite (Pi (+ xi0 k1)) xi0 (- 3)) (+ xi0 xi0))))
            (check-sat)
        )";
        std::string r1 = run_smt2(uflia_mc, {{":model-check-mode", "true"}});
        CHECK(trim(r1) == "sat");
        CHECK(r1.find("ERROR") == std::string::npos && r1.find("(error") == std::string::npos);
        std::string r2 = run_smt2(uflia_mc, {{":ef-solver", "on"}, {":model-check-mode", "true"}});
        CHECK(trim(r2) == "sat");
        CHECK(r2.find("ERROR") == std::string::npos && r2.find("(error") == std::string::npos);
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

// =========================================================================
// Rigorous SMT-Backed MBP Soundness & Model-Preservation Property Tests
// =========================================================================

static bool term_has_mbp_leak(const Term* root) {
    if (!root) return false;
    std::vector<const Term*> stk{root};
    while (!stk.empty()) {
        const Term* t = stk.back();
        stk.pop_back();
        if (!t) continue;
        if (t->is_variable()) {
            std::string_view nm = t->as_var()->name();
            if (nm.starts_with("mbp_")) return true;
        } else if (t->is_annotated()) {
            stk.push_back(t->as_annot()->subterm());
        } else if (t->is_let()) {
            for (Term* v : t->as_let()->values()) stk.push_back(v);
            stk.push_back(t->as_let()->subterm());
        } else if (t->is_application()) {
            const FunctionSymbol* fn = t->as_app()->function();
            if (fn->is_model_value()) return true;
            for (Term* p : t->as_app()->parameters()) stk.push_back(p);
        }
    }
    return false;
}

// Verify BOTH `M |= G` (SAT) AND `G => qe_formula` (UNSAT of `G /\ !qe_formula`).
static void check_mbp_sound_and_model_true(const std::string& decls,
                                           const std::string& model_asserts,
                                           const std::string& proj_str,
                                           const std::string& qe_str,
                                           const std::string& logic = "ALL") {
    {
        std::ostringstream smt;
        smt << "(set-logic " << logic << ")\n"
            << decls << "\n"
            << model_asserts << "\n"
            << "(assert " << proj_str << ")\n(check-sat)\n";
        std::string r = trim(run_smt2(smt.str(), {{":ef-solver", "off"}}));
        if (r != "sat") {
            std::cerr << "MODEL PRESERVATION FAILED (got " << r << "):\n" << smt.str() << "\nQE: " << qe_str << "\n";
        }
        CHECK(r == "sat");
    }
    {
        std::ostringstream smt;
        smt << "(set-logic " << logic << ")\n"
            << decls << "\n"
            << "(assert " << proj_str << ")\n"
            << "(assert (not " << qe_str << "))\n(check-sat)\n";
        std::string ef_opt = (qe_str.rfind("(exists", 0) == 0) ? "on" : "off";
        std::string r = trim(run_smt2(smt.str(), {{":ef-solver", ef_opt}}));
        if (r != "unsat") {
            std::cerr << "IMPLICATION SOUNDNESS FAILED (got " << r << "):\n" << smt.str() << "\n";
        }
        CHECK(r == "unsat");
    }
}

static void test_bv_mbp_advanced_soundness() {
    Theory th;
    th.set_logic(Logics::all_logic());
    Sort* bv8 = th.get_bitvec_sort(8);
    Sort* bv4 = th.get_bitvec_sort(4);
    Sort* s2[2] = {bv8, bv8};
    Sort* s2_4[2] = {bv4, bv4};

    Term* v = th.term(th.declare_fun("v", {}, bv8));
    Term* x = th.term(th.declare_fun("x", {}, bv8));
    Term* y = th.term(th.declare_fun("y", {}, bv8));
    Term* z = th.term(th.declare_fun("z", {}, bv8));

    const std::string decl8 =
        "(declare-const x (_ BitVec 8)) (declare-const y (_ BitVec 8)) (declare-const z (_ BitVec 8))";

    // 1. Even-coefficient BV multiplication: (= (bvmul #x06 v) y) /\ (= (extract 0 0 v) #b1)
    //    6 = 2 * 3, 3^{-1} mod 128 = 43 (0x2b).
    //    M(v) = 0x53 (83), M(y) = (6 * 83) mod 256 = 0xf2 (242).
    //    Even mul must keep `y` symbolic (not pin `v = 0x53`!) while enforcing low-bit divisibility `y[0]=0`!
    {
        std::array<std::string_view, 2> i00{"0", "0"};
        Sort* s1[1] = {bv8};
        Term* lsb_v = th.term(th.get_function_with_result(smtlib::EXTRACT, i00, nullptr, s1), v);
        std::vector<Term*> lits = {
            th.mk_eq(th.term(th.get_function(smtlib::BVMUL, s2), th.bitvec_const(BigInt(6), 8), v), y),
            th.mk_eq(lsb_v, th.bitvec_const(BigInt(1), 1)),
        };
        auto eval = [&](Term* t) -> Term* {
            if (t == v) return th.bitvec_const(BigInt(0x53), 8);
            if (t == y) return th.bitvec_const(BigInt(0xf2), 8);
            return t;
        };
        std::vector<Term*> out;
        CHECK(mbp::project_bv_cube(th, eval, lits, {v}, out));
        for (Term* l : out) { CHECK(!term_contains_symbol(l, v)); CHECK(!term_has_mbp_leak(l)); }
        std::string ps = format_cube_conj(out);
        // Exact QE: y[0:0] = 0 /\ (43 * y[7:1])[0:0] = 1 (which equals y[1:1] = 1!)
        std::string qe = "(and (= ((_ extract 0 0) y) #b0) (= ((_ extract 0 0) (bvmul (_ bv43 7) ((_ extract 7 1) y))) #b1))";
        check_mbp_sound_and_model_true(decl8, "(assert (= y #xf2))", ps, qe, "QF_BV");
        // Verify symbolic generality: y = #x06 (v = 1) must ALSO satisfy `ps` (would fail if v were pinned to 0x53)!
        std::ostringstream gen_chk;
        gen_chk << "(set-logic QF_BV)\n" << decl8 << "\n(assert (= y #x06))\n(assert " << ps << ")\n(check-sat)\n";
        CHECK(trim(run_smt2(gen_chk.str())) == "sat");
    }

    // 2. Affine even-coefficient BV equation: (= (bvadd (bvmul #x04 v) x) y)
    //    M(v) = 0x25, M(x) = 0x10, M(y) = (4*0x25 + 0x10) mod 256 = 0xa4.
    {
        std::vector<Term*> lits = {
            th.mk_eq(th.term(th.get_function(smtlib::BVADD, s2),
                             th.term(th.get_function(smtlib::BVMUL, s2), th.bitvec_const(BigInt(4), 8), v), x),
                     y),
        };
        auto eval = [&](Term* t) -> Term* {
            if (t == v) return th.bitvec_const(BigInt(0x25), 8);
            if (t == x) return th.bitvec_const(BigInt(0x10), 8);
            if (t == y) return th.bitvec_const(BigInt(0xa4), 8);
            return t;
        };
        std::vector<Term*> out;
        CHECK(mbp::project_bv_cube(th, eval, lits, {v}, out));
        for (Term* l : out) { CHECK(!term_contains_symbol(l, v)); CHECK(!term_has_mbp_leak(l)); }
        std::string ps = format_cube_conj(out);
        // Exact QE: (y - x) divisible by 4, i.e., ((_ extract 1 0) (bvsub y x)) = #b00
        std::string qe = "(= ((_ extract 1 0) (bvsub y x)) #b00)";
        check_mbp_sound_and_model_true(decl8, "(assert (= x #x10)) (assert (= y #xa4))", ps, qe, "QF_BV");
        // Symbolic generality: x = #x03, y = #x07 also satisfies ps!
        std::ostringstream gen_chk;
        gen_chk << "(set-logic QF_BV)\n" << decl8 << "\n(assert (= x #x03)) (assert (= y #x07))\n(assert " << ps << ")\n(check-sat)\n";
        CHECK(trim(run_smt2(gen_chk.str())) == "sat");
    }

    // 3. Constant shifts: bvshl, bvlshr, bvashr
    // 3a. (= (bvshl v #x02) x) /\ (= (bvlshr v #x02) y)
    //     M(v) = 0x5c (0101_1100): bvshl=0x70, bvlshr=0x17
    {
        std::vector<Term*> lits = {
            th.mk_eq(th.term(th.get_function(smtlib::BVSHL, s2), v, th.bitvec_const(BigInt(2), 8)), x),
            th.mk_eq(th.term(th.get_function(smtlib::BVLSHR, s2), v, th.bitvec_const(BigInt(2), 8)), y),
        };
        auto eval = [&](Term* t) -> Term* {
            if (t == v) return th.bitvec_const(BigInt(0x5c), 8);
            if (t == x) return th.bitvec_const(BigInt(0x70), 8);
            if (t == y) return th.bitvec_const(BigInt(0x17), 8);
            return t;
        };
        std::vector<Term*> out;
        CHECK(mbp::project_bv_cube(th, eval, lits, {v}, out));
        for (Term* l : out) { CHECK(!term_contains_symbol(l, v)); CHECK(!term_has_mbp_leak(l)); }
        std::string ps = format_cube_conj(out);
        // Exact QE: x[1:0]=0 /\ y[7:6]=0 /\ x[7:4]=y[3:0] (overlap bits v[5:2]!)
        std::string qe = "(and (= ((_ extract 1 0) x) #b00) (= ((_ extract 7 6) y) #b00) (= ((_ extract 7 4) x) ((_ extract 3 0) y)))";
        check_mbp_sound_and_model_true(decl8, "(assert (= x #x70)) (assert (= y #x17))", ps, qe, "QF_BV");
    }
    // 3b. (= (bvashr v #x03) x) with negative M(v) = 0x95 -> M(x) = 0xf2 (1111_0010)
    {
        std::vector<Term*> lits = {
            th.mk_eq(th.term(th.get_function(smtlib::BVASHR, s2), v, th.bitvec_const(BigInt(3), 8)), x),
        };
        auto eval = [&](Term* t) -> Term* {
            if (t == v) return th.bitvec_const(BigInt(0x95), 8);
            if (t == x) return th.bitvec_const(BigInt(0xf2), 8);
            return t;
        };
        std::vector<Term*> out;
        CHECK(mbp::project_bv_cube(th, eval, lits, {v}, out));
        for (Term* l : out) { CHECK(!term_contains_symbol(l, v)); CHECK(!term_has_mbp_leak(l)); }
        std::string ps = format_cube_conj(out);
        // Exact QE: top 3 bits of x equal bit 4 of x!
        std::string qe = "(= ((_ extract 7 5) x) ((_ repeat 3) ((_ extract 4 4) x)))";
        check_mbp_sound_and_model_true(decl8, "(assert (= x #xf2))", ps, qe, "QF_BV");
        // Also positive x = #x05 must satisfy ps!
        std::ostringstream gen_chk;
        gen_chk << "(set-logic QF_BV)\n" << decl8 << "\n(assert (= x #x05))\n(assert " << ps << ")\n(check-sat)\n";
        CHECK(trim(run_smt2(gen_chk.str())) == "sat");
    }

    // 4. Constant-mask bitwise equations: (= (bvand #x0f v) x) /\ (= (bvand #xf0 v) y) /\ (= (bvor #x3c v) z)
    //    M(v) = 0xab -> x = 0x0b, y = 0xa0, z = 0xbf
    {
        std::vector<Term*> lits = {
            th.mk_eq(th.term(th.get_function(smtlib::BVAND, s2), th.bitvec_const(BigInt(0x0f), 8), v), x),
            th.mk_eq(th.term(th.get_function(smtlib::BVAND, s2), th.bitvec_const(BigInt(0xf0), 8), v), y),
            th.mk_eq(th.term(th.get_function(smtlib::BVOR, s2), th.bitvec_const(BigInt(0x3c), 8), v), z),
        };
        auto eval = [&](Term* t) -> Term* {
            if (t == v) return th.bitvec_const(BigInt(0xab), 8);
            if (t == x) return th.bitvec_const(BigInt(0x0b), 8);
            if (t == y) return th.bitvec_const(BigInt(0xa0), 8);
            if (t == z) return th.bitvec_const(BigInt(0xbf), 8);
            return t;
        };
        std::vector<Term*> out;
        CHECK(mbp::project_bv_cube(th, eval, lits, {v}, out));
        for (Term* l : out) { CHECK(!term_contains_symbol(l, v)); CHECK(!term_has_mbp_leak(l)); }
        std::string ps = format_cube_conj(out);
        // Exact QE: v is uniquely determined as (bvor x y), so x[7:4]=0 /\ y[3:0]=0 /\ (bvor #x3c (bvor x y)) = z
        std::string qe = "(and (= ((_ extract 7 4) x) #x0) (= ((_ extract 3 0) y) #x0) (= (bvor #x3c (bvor x y)) z))";
        check_mbp_sound_and_model_true(decl8, "(assert (= x #x0b)) (assert (= y #xa0)) (assert (= z #xbf))", ps, qe, "QF_BV");
        // Verify symbolic generality: v = 0x41 -> x = 0x01, y = 0x40, z = 0x7d must also satisfy ps!
        std::ostringstream gen_chk;
        gen_chk << "(set-logic QF_BV)\n" << decl8
                << "\n(assert (= x #x01)) (assert (= y #x40)) (assert (= z #x7d))\n(assert " << ps << ")\n(check-sat)\n";
        CHECK(trim(run_smt2(gen_chk.str())) == "sat");
    }

    // 5. Mixed signed + unsigned bounds on the same `v` (both non-negative and negative model sign bit!)
    //    5a. Non-negative M(v)=5: (bvslt x v) /\ (bvule v y) /\ (bvsle v z) with M(x)=-3 (0xfd), M(y)=20, M(z)=10
    {
        std::vector<Term*> lits = {
            th.term(th.get_function(smtlib::BVSLT, s2), x, v),
            th.term(th.get_function(smtlib::BVULE, s2), v, y),
            th.term(th.get_function(smtlib::BVSLE, s2), v, z),
        };
        auto eval = [&](Term* t) -> Term* {
            if (t == x) return th.bitvec_const(BigInt(0xfd), 8);
            if (t == v) return th.bitvec_const(BigInt(5), 8);
            if (t == y) return th.bitvec_const(BigInt(20), 8);
            if (t == z) return th.bitvec_const(BigInt(10), 8);
            return t;
        };
        std::vector<Term*> out;
        CHECK(mbp::project_bv_cube(th, eval, lits, {v}, out));
        for (Term* l : out) { CHECK(!term_contains_symbol(l, v)); CHECK(!term_has_mbp_leak(l)); }
        std::string ps = format_cube_conj(out);
        // Verify using witness v = #x00 (since x <s 0 <=u y,z whenever x is neg and z >=s 0!)
        // Even stronger: check against exact 4-bit version below + witness here:
        std::string qe_wit = "(and (bvslt x #x00) (bvule #x00 y) (bvsle #x00 z))";
        check_mbp_sound_and_model_true(decl8, "(assert (= x #xfd)) (assert (= y #x14)) (assert (= z #x0a))",
                                       ps, qe_wit, "QF_BV");
    }
    //    5b. Negative M(v)=0xf0 (-16): (bvuge v x) /\ (bvslt v y) /\ (bvsle z v)
    //        with M(x)=0xe0, M(y)=0x05 (+5), M(z)=0xd0 (-48)
    {
        std::vector<Term*> lits = {
            th.term(th.get_function(smtlib::BVUGE, s2), v, x),
            th.term(th.get_function(smtlib::BVSLT, s2), v, y),
            th.term(th.get_function(smtlib::BVSLE, s2), z, v),
        };
        auto eval = [&](Term* t) -> Term* {
            if (t == v) return th.bitvec_const(BigInt(0xf0), 8);
            if (t == x) return th.bitvec_const(BigInt(0xe0), 8);
            if (t == y) return th.bitvec_const(BigInt(0x05), 8);
            if (t == z) return th.bitvec_const(BigInt(0xd0), 8);
            return t;
        };
        std::vector<Term*> out;
        CHECK(mbp::project_bv_cube(th, eval, lits, {v}, out));
        for (Term* l : out) { CHECK(!term_contains_symbol(l, v)); CHECK(!term_has_mbp_leak(l)); }
        std::string ps = format_cube_conj(out);
        // Exact witness: v = max_u(x, z, #x80) = x (since M(x)=0xe0 >= M(z)=0xd0 >= 0x80)
        std::string qe_wit = "(and (bvuge x x) (bvslt x y) (bvsle z x))";
        check_mbp_sound_and_model_true(decl8, "(assert (= x #xe0)) (assert (= y #x05)) (assert (= z #xd0))",
                                       ps, qe_wit, "QF_BV");
    }

    // 6. Affine-offset BV bounds (both no-overflow AND wraparound!) on 4-bit BV with EXACT 16-way QE check!
    {
        Term* v4 = th.term(th.declare_fun("v4", {}, bv4));
        Term* a4 = th.term(th.declare_fun("a4", {}, bv4));
        Term* b4 = th.term(th.declare_fun("b4", {}, bv4));
        Term* c4 = th.term(th.declare_fun("c4", {}, bv4));
        const std::string decl4 =
            "(declare-const a4 (_ BitVec 4)) (declare-const b4 (_ BitVec 4)) (declare-const c4 (_ BitVec 4))";

        auto exact_qe_4bit = [&](const std::vector<Term*>& lits) -> std::string {
            std::ostringstream oss;
            oss << "(or";
            for (uint64_t val = 0; val < 16; ++val) {
                std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> sub{{v4, th.bitvec_const(BigInt(val), 4)}};
                oss << " (and";
                for (Term* l : lits) {
                    Term* sl = transform_term(th, l, [&](Term* t) { return t == v4 ? sub[v4] : t; });
                    oss << " " << print_term::format_term(sl, false);
                }
                oss << ")";
            }
            oss << ")";
            return oss.str();
        };

        // 6a. No-overflow affine unsigned + signed: (bvule (bvadd v4 c4) b4) /\ (bvuge v4 a4) /\ (bvsle (bvsub v4 #x1) b4)
        std::vector<Term*> lits_no_ov = {
            th.term(th.get_function(smtlib::BVULE, s2_4),
                    th.term(th.get_function(smtlib::BVADD, s2_4), v4, c4), b4),
            th.term(th.get_function(smtlib::BVUGE, s2_4), v4, a4),
            th.term(th.get_function(smtlib::BVSLE, s2_4),
                    th.term(th.get_function(smtlib::BVSUB, s2_4), v4, th.bitvec_const(BigInt(1), 4)), b4),
        };
        // Model 1 (no wrap): v4=3, c4=2, a4=1, b4=6
        {
            auto eval = [&](Term* t) -> Term* {
                if (t == v4) return th.bitvec_const(BigInt(3), 4);
                if (t == c4) return th.bitvec_const(BigInt(2), 4);
                if (t == a4) return th.bitvec_const(BigInt(1), 4);
                if (t == b4) return th.bitvec_const(BigInt(6), 4);
                return t;
            };
            std::vector<Term*> out;
            CHECK(mbp::project_bv_cube(th, eval, lits_no_ov, {v4}, out));
            for (Term* l : out) { CHECK(!term_contains_symbol(l, v4)); CHECK(!term_has_mbp_leak(l)); }
            check_mbp_sound_and_model_true(
                decl4, "(assert (= a4 #x1)) (assert (= b4 #x6)) (assert (= c4 #x2))",
                format_cube_conj(out), exact_qe_4bit(lits_no_ov), "QF_BV");
        }
        // Model 2 (unsigned wraparound!): v4=14 (0xe), c4=5 -> v4+c4 = 3 <=u b4=4, a4=12 (0xc), v4-1=13 (-3) <=s 4!
        {
            auto eval = [&](Term* t) -> Term* {
                if (t == v4) return th.bitvec_const(BigInt(14), 4);
                if (t == c4) return th.bitvec_const(BigInt(5), 4);
                if (t == a4) return th.bitvec_const(BigInt(12), 4);
                if (t == b4) return th.bitvec_const(BigInt(4), 4);
                return t;
            };
            std::vector<Term*> out;
            CHECK(mbp::project_bv_cube(th, eval, lits_no_ov, {v4}, out));
            for (Term* l : out) { CHECK(!term_contains_symbol(l, v4)); CHECK(!term_has_mbp_leak(l)); }
            check_mbp_sound_and_model_true(
                decl4, "(assert (= a4 #xc)) (assert (= b4 #x4)) (assert (= c4 #x5))",
                format_cube_conj(out), exact_qe_4bit(lits_no_ov), "QF_BV");
        }
    }

    std::cout << "[PASS] test_bv_mbp_advanced_soundness\n";
    ++g_passed;
}

static void test_array_dt_mbp_advanced_soundness() {
    // 1. Uninterpreted-sort index diff witness: (not (= a b)) over (Array U Int) with differing const defaults
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        Sort* u_s = th.get_sort(th.declare_sort("U", 0), {}, {});
        Sort* is = th.int_sort();
        Sort* aus = th.get_array_sort(u_s, is);
        Term* a = th.term(th.declare_fun("a", {}, aus));
        Term* b = th.term(th.declare_fun("b", {}, aus));
        Term* u0 = th.term(th.declare_fun("u0", {}, u_s));
        Term* ma = th.term(th.get_store_fun(aus), th.term(th.get_const_array_fun(aus), th.numeral(0, is)),
                           u0, th.numeral(5, is));
        Term* mb = th.term(th.get_store_fun(aus), th.term(th.get_const_array_fun(aus), th.numeral(1, is)),
                           u0, th.numeral(5, is));
        auto eval = [&](Term* t) -> Term* {
            if (t == a) return ma;
            if (t == b) return mb;
            if (t == u0) return u0;
            return t;
        };
        std::vector<Term*> lits = {th.mk_not(th.mk_eq(a, b))};
        std::vector<Term*> out;
        CHECK(mbp::project_array_cube(th, eval, lits, {a}, out));
        for (Term* l : out) { CHECK(!term_contains_symbol(l, a)); CHECK(!term_has_mbp_leak(l)); }
        // Exists a : (Array U Int). a != b is identically true!
        std::string ps = format_cube_conj(out);
        check_mbp_sound_and_model_true(
            "(declare-sort U 0) (declare-const b (Array U Int)) (declare-const u0 U)",
            "(assert (= b (store ((as const (Array U Int)) 1) u0 5)))",
            ps, "true", "ALL");
    }

    // 2. Datatype-sort index diff witness: (not (= a b)) /\ (= (select a nil) x) over (Array List Int)
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        Sort* is = th.int_sort();
        SortSymbol* lsym = th.declare_datatype_symbol("List", 0);
        Sort* ls = th.get_sort(lsym, {}, {});
        std::vector<DataTypeConstructor> ctors(2);
        ctors[0].name = "nil";
        ctors[1].name = "cons";
        ctors[1].selectors = {"hd", "tl"};
        ctors[1].selector_sorts = {is, ls};
        th.register_datatype_constructors(lsym, {}, std::move(ctors));
        FunctionSymbol* nil_f = th.instantiate_dt_constructor(lsym, 0, {});

        Sort* als = th.get_array_sort(ls, is);
        Term* a = th.term(th.declare_fun("a", {}, als));
        Term* b = th.term(th.declare_fun("b", {}, als));
        Term* x = th.term(th.declare_fun("x", {}, is));
        Term* nil_t = th.term(nil_f);

        Term* ma = th.term(th.get_store_fun(als), th.term(th.get_const_array_fun(als), th.numeral(0, is)),
                           nil_t, th.numeral(7, is));
        Term* mb = th.term(th.get_store_fun(als), th.term(th.get_const_array_fun(als), th.numeral(1, is)),
                           nil_t, th.numeral(7, is));
        auto eval = [&](Term* t) -> Term* {
            if (t == a) return ma;
            if (t == b) return mb;
            if (t == x) return th.numeral(7, is);
            return t;
        };
        std::vector<Term*> lits = {
            th.mk_not(th.mk_eq(a, b)),
            th.mk_eq(th.term(th.get_select_fun(als), a, nil_t), x),
        };
        std::vector<Term*> out;
        CHECK(mbp::project_array_cube(th, eval, lits, {a}, out));
        for (Term* l : out) { CHECK(!term_contains_symbol(l, a)); CHECK(!term_has_mbp_leak(l)); }
        // Because List is infinite, for any b, x there exists a with a[nil]=x and a != b!
        check_mbp_sound_and_model_true(
            "(declare-datatypes ((List 0)) (((nil) (cons (hd Int) (tl List)))))\n"
            "(declare-const b (Array List Int)) (declare-const x Int)",
            "(assert (= b (store ((as const (Array List Int)) 1) nil 7))) (assert (= x 7))",
            format_cube_conj(out), "true", "ALL");
    }

    // 3. Nested 2D array update store-chain inversion:
    //    (= m2 (store m i (store (select m i) j v))) /\ (= (select (select m i2) j2) x)
    //    Eliminate `m` keeping `m2, i, j, v, i2, j2, x` (with M(i) != M(i2))!
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        Sort* is = th.int_sort();
        Sort* a1 = th.get_array_sort(is, is);
        Sort* a2 = th.get_array_sort(is, a1);
        auto* sel1 = th.get_select_fun(a1);
        auto* sto1 = th.get_store_fun(a1);
        auto* sel2 = th.get_select_fun(a2);
        auto* sto2 = th.get_store_fun(a2);

        Term* m = th.term(th.declare_fun("m", {}, a2));
        Term* m2 = th.term(th.declare_fun("m2", {}, a2));
        Term* i = th.term(th.declare_fun("i", {}, is));
        Term* j = th.term(th.declare_fun("j", {}, is));
        Term* v = th.term(th.declare_fun("v", {}, is));
        Term* i2 = th.term(th.declare_fun("i2", {}, is));
        Term* j2 = th.term(th.declare_fun("j2", {}, is));
        Term* x = th.term(th.declare_fun("x", {}, is));

        Term* row0 = th.term(th.get_const_array_fun(a1), th.numeral(3, is));
        Term* mm = th.term(th.get_const_array_fun(a2), row0);
        Term* row_upd = th.term(sto1, row0, th.numeral(2, is), th.numeral(9, is));
        Term* mm2 = th.term(sto2, mm, th.numeral(1, is), row_upd);

        auto eval = [&](Term* t) -> Term* {
            if (t == m) return mm;
            if (t == m2) return mm2;
            if (t == i) return th.numeral(1, is);
            if (t == j) return th.numeral(2, is);
            if (t == v) return th.numeral(9, is);
            if (t == i2) return th.numeral(4, is);
            if (t == j2) return th.numeral(5, is);
            if (t == x) return th.numeral(3, is);
            return t;
        };
        std::vector<Term*> lits = {
            th.mk_eq(m2, th.term(sto2, m, i, th.term(sto1, th.term(sel2, m, i), j, v))),
            th.mk_eq(th.term(sel1, th.term(sel2, m, i2), j2), x),
        };
        std::vector<Term*> out;
        CHECK(mbp::project_array_cube(th, eval, lits, {m}, out));
        for (Term* l : out) { CHECK(!term_contains_symbol(l, m)); CHECK(!term_has_mbp_leak(l)); }
        std::string ps = format_cube_conj(out);
        // Must preserve symbolic relation: m2[i][j] = v /\ (i != i2 => m2[i2][j2] = x)!
        std::string decls =
            "(declare-const m2 (Array Int (Array Int Int)))\n"
            "(declare-const i Int) (declare-const j Int) (declare-const v Int)\n"
            "(declare-const i2 Int) (declare-const j2 Int) (declare-const x Int)";
        std::string m_ass =
            "(assert (= i 1)) (assert (= j 2)) (assert (= v 9)) (assert (= i2 4)) (assert (= j2 5)) (assert (= x 3))\n"
            "(assert (= m2 (store ((as const (Array Int (Array Int Int))) ((as const (Array Int Int)) 3)) 1 "
            "(store ((as const (Array Int Int)) 3) 2 9))))";
        std::string qe = "(and (= (select (select m2 i) j) v) (distinct i i2) (= (select (select m2 i2) j2) x))";
        check_mbp_sound_and_model_true(decls, m_ass, ps, qe, "ALL");
    }

    // 4. Store-on-keep-array-with-elim-index (no array eliminated — only Int index `k` eliminated!)
    //    (= (select (store a k v) j) x) /\ (>= k 0) with M(k) = M(j) = 4, M(v) = M(x) = 11
    //    Must project symbolically to `(>= j 0) /\ (= v x)` instead of pinning `k = 4`!
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        Sort* is = th.int_sort();
        Sort* as = th.get_array_sort(is, is);
        Sort* i2[2] = {is, is};
        Term* a = th.term(th.declare_fun("a", {}, as));
        Term* k = th.term(th.declare_fun("k", {}, is));
        Term* j = th.term(th.declare_fun("j", {}, is));
        Term* v = th.term(th.declare_fun("v", {}, is));
        Term* x = th.term(th.declare_fun("x", {}, is));
        Term* ma = th.term(th.get_const_array_fun(as), th.numeral(0, is));
        auto eval = [&](Term* t) -> Term* {
            if (t == a) return ma;
            if (t == k || t == j) return th.numeral(4, is);
            if (t == v || t == x) return th.numeral(11, is);
            return t;
        };
        std::vector<Term*> fs = {
            th.mk_eq(th.term(th.get_select_fun(as), th.term(th.get_store_fun(as), a, k, v), j), x),
            th.term(th.get_function(smtlib::GEQ, i2), k, th.numeral(0, is)),
        };
        Term* g = mbp::generalize_model(th, eval, fs, std::array<Term*, 1>{k}, mbp::GenMode::PROJ_LOCAL);
        CHECK(g && g != th.false_term());
        CHECK(!term_contains_symbol(g, k));
        CHECK(!term_has_mbp_leak(g));
        std::string gs = print_term::format_term(g, false);
        std::string decls = "(declare-const a (Array Int Int)) (declare-const j Int) (declare-const v Int) (declare-const x Int)";
        // Witness k = j: (>= j 0) /\ (= v x)
        check_mbp_sound_and_model_true(
            decls,
            "(assert (= a ((as const (Array Int Int)) 0))) (assert (= j 4)) (assert (= v 11)) (assert (= x 11))",
            gs, "(and (>= j 0) (= (select (store a j v) j) x))", "ALL");
        // Verify symbolic generality: j = 99, v = 5, x = 5 must ALSO satisfy `gs`!
        std::ostringstream gen_chk;
        gen_chk << "(set-logic ALL)\n" << decls
                << "\n(assert (= j 99)) (assert (= v 5)) (assert (= x 5))\n(assert " << gs << ")\n(check-sat)\n";
        CHECK(trim(run_smt2(gen_chk.str())) == "sat");
    }

    // 5. Shallow DT projection (untouched deep recursive DT subfield NOT expanded!) + DT+LIA
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        Sort* is = th.int_sort();
        Sort* i2[2] = {is, is};
        SortSymbol* lsym = th.declare_datatype_symbol("List", 0);
        Sort* ls = th.get_sort(lsym, {}, {});
        std::vector<DataTypeConstructor> ctors(2);
        ctors[0].name = "nil";
        ctors[1].name = "cons";
        ctors[1].selectors = {"hd", "tl"};
        ctors[1].selector_sorts = {is, ls};
        th.register_datatype_constructors(lsym, {}, std::move(ctors));
        FunctionSymbol* nil_f = th.instantiate_dt_constructor(lsym, 0, {});
        FunctionSymbol* cons_f = th.instantiate_dt_constructor(lsym, 1, {});
        FunctionSymbol* hd_f = th.instantiate_dt_selector(lsym, 1, 0, {});
        FunctionSymbol* is_cons_f = th.instantiate_dt_tester(lsym, "cons", ls);

        Term* v = th.term(th.declare_fun("v", {}, ls));
        Term* l = th.term(th.declare_fun("l", {}, ls));
        Term* x = th.term(th.declare_fun("x", {}, is));
        Term* y = th.term(th.declare_fun("y", {}, is));
        // Build a very deep model value for `v`'s untouched tail!
        Term* deep_v = th.term(nil_f);
        for (int d = 0; d < 40; ++d) deep_v = th.term(cons_f, th.numeral(d, is), deep_v);
        deep_v = th.term(cons_f, th.numeral(5, is), deep_v);

        auto eval = [&](Term* t) -> Term* {
            if (t == v) return deep_v;
            if (t == l) return th.term(nil_f);
            if (t == x) return th.numeral(3, is);
            if (t == y) return th.numeral(9, is);
            return t;
        };
        // ((_ is cons) v) /\ (< x (hd v)) /\ (< (hd v) y) /\ (not (= v l))
        std::vector<Term*> fs = {
            th.term(is_cons_f, v),
            th.term(th.get_function(smtlib::LT, i2), x, th.term(hd_f, v)),
            th.term(th.get_function(smtlib::LT, i2), th.term(hd_f, v), y),
            th.mk_not(th.mk_eq(v, l)),
        };
        Term* g = mbp::generalize_model(th, eval, fs, std::array<Term*, 1>{v}, mbp::GenMode::DEFAULT);
        CHECK(g && g != th.false_term());
        CHECK(!term_contains_symbol(g, v));
        CHECK(!term_has_mbp_leak(g));
        // Exact QE over Int+List: (<= (+ x 2) y) /\ (not ((_ is cons) l)) (from shallow ctor mismatch split!)
        check_mbp_sound_and_model_true(
            "(declare-datatypes ((List 0)) (((nil) (cons (hd Int) (tl List)))))\n"
            "(declare-const l List) (declare-const x Int) (declare-const y Int)",
            "(assert (= l nil)) (assert (= x 3)) (assert (= y 9))",
            print_term::format_term(g, false),
            "(and (< x (+ x 1)) (< (+ x 1) y) (not (= (cons (+ x 1) nil) l)))", "ALL");
    }

    // 5b. DT MBP soundness regression: mixed finite/infinite DT with negative tester + 2 disequalities
    //     OptPair = pair(a: Bool) | big(x: Int); phi = !(is-big v) /\ v != x /\ v != y
    //     M(v) = pair(true), M(x) = pair(false), M(y) = pair(false).
    //     Must NOT drop to `true` because at x = pair(true), y = pair(false) no valid `v` exists!
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        Sort* is = th.int_sort();
        Sort* bs = th.bool_sort();
        SortSymbol* osym = th.declare_datatype_symbol("OptPair", 0);
        Sort* os = th.get_sort(osym, {}, {});
        std::vector<DataTypeConstructor> ctors(2);
        ctors[0].name = "pair";
        ctors[0].selectors = {"pa"};
        ctors[0].selector_sorts = {bs};
        ctors[1].name = "big";
        ctors[1].selectors = {"bx"};
        ctors[1].selector_sorts = {is};
        th.register_datatype_constructors(osym, {}, std::move(ctors));
        FunctionSymbol* pair_f = th.instantiate_dt_constructor(osym, 0, {});
        FunctionSymbol* is_big_f = th.instantiate_dt_tester(osym, "big", os);

        Term* v = th.term(th.declare_fun("v", {}, os));
        Term* x = th.term(th.declare_fun("x", {}, os));
        Term* y = th.term(th.declare_fun("y", {}, os));
        Term* pt = th.term(pair_f, th.true_term());
        Term* pf = th.term(pair_f, th.false_term());

        auto eval = [&](Term* t) -> Term* {
            if (t == v) return pt;
            if (t == x || t == y) return pf;
            return t;
        };
        std::vector<Term*> fs = {
            th.mk_not(th.term(is_big_f, v)),
            th.mk_not(th.mk_eq(v, x)),
            th.mk_not(th.mk_eq(v, y)),
        };
        Term* g = mbp::generalize_model(th, eval, fs, std::array<Term*, 1>{v}, mbp::GenMode::DEFAULT);
        CHECK(g && g != th.false_term());
        CHECK(!term_contains_symbol(g, v));
        CHECK(!term_has_mbp_leak(g));
        // Exact QE of `exists v. !(is-big v) /\ v != x /\ v != y`:
        //   (pair true != x /\ pair true != y) \/ (pair false != x /\ pair false != y)
        std::string decls =
            "(declare-datatypes ((OptPair 0)) (((pair (pa Bool)) (big (bx Int)))))\n"
            "(declare-const x OptPair) (declare-const y OptPair)";
        std::string exact_qe =
            "(or (and (not (= (pair true) x)) (not (= (pair true) y))) "
            "    (and (not (= (pair false) x)) (not (= (pair false) y))))";
        std::string gs = print_term::format_term(g, false);
        check_mbp_sound_and_model_true(
            decls,
            "(assert (= x (pair false))) (assert (= y (pair false)))",
            gs, exact_qe, "ALL");
        // Explicitly check that the counterexample x = pair(true), y = pair(false) is rejected by G!
        std::ostringstream ce_chk;
        ce_chk << "(set-logic ALL)\n" << decls
               << "\n(assert (= x (pair true))) (assert (= y (pair false)))\n(assert " << gs << ")\n(check-sat)\n";
        CHECK(trim(run_smt2(ce_chk.str())) == "unsat");
    }

    // 5c. DT MBP soundness regression: finite 3-element enum with 1 negative tester + 2 disequalities
    //     Color = R | G | B; phi = !(is-R v) /\ v != x /\ v != y
    //     M(v) = G, M(x) = B, M(y) = B. Only 2 non-R values remain, so 2 disequalities can exhaust them!
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        SortSymbol* csym = th.declare_datatype_symbol("Color", 0);
        Sort* cs = th.get_sort(csym, {}, {});
        std::vector<DataTypeConstructor> ctors(3);
        ctors[0].name = "R";
        ctors[1].name = "G";
        ctors[2].name = "B";
        th.register_datatype_constructors(csym, {}, std::move(ctors));
        FunctionSymbol* g_f = th.instantiate_dt_constructor(csym, 1, {});
        FunctionSymbol* b_f = th.instantiate_dt_constructor(csym, 2, {});
        FunctionSymbol* is_r_f = th.instantiate_dt_tester(csym, "R", cs);

        Term* v = th.term(th.declare_fun("v", {}, cs));
        Term* x = th.term(th.declare_fun("x", {}, cs));
        Term* y = th.term(th.declare_fun("y", {}, cs));
        auto eval = [&](Term* t) -> Term* {
            if (t == v) return th.term(g_f);
            if (t == x || t == y) return th.term(b_f);
            return t;
        };
        std::vector<Term*> fs = {
            th.mk_not(th.term(is_r_f, v)),
            th.mk_not(th.mk_eq(v, x)),
            th.mk_not(th.mk_eq(v, y)),
        };
        Term* g = mbp::generalize_model(th, eval, fs, std::array<Term*, 1>{v}, mbp::GenMode::DEFAULT);
        CHECK(g && g != th.false_term());
        CHECK(!term_contains_symbol(g, v));
        CHECK(!term_has_mbp_leak(g));
        std::string decls =
            "(declare-datatypes ((Color 0)) (((R) (G) (B))))\n"
            "(declare-const x Color) (declare-const y Color)";
        std::string exact_qe =
            "(or (and (not (= G x)) (not (= G y))) (and (not (= B x)) (not (= B y))))";
        std::string gs = print_term::format_term(g, false);
        check_mbp_sound_and_model_true(
            decls, "(assert (= x B)) (assert (= y B))", gs, exact_qe, "ALL");
        std::ostringstream ce_chk;
        ce_chk << "(set-logic ALL)\n" << decls
               << "\n(assert (= x G)) (assert (= y B))\n(assert " << gs << ")\n(check-sat)\n";
        CHECK(trim(run_smt2(ce_chk.str())) == "unsat");
    }

    // 5d. DT MBP soundness regression: DT wrapping `(Array Int U)` (uninterpreted value sort U may have |U|=1!)
    //     WrapU = wu(arr: (Array Int U)); phi = (not (= v x)) with M(v) = wu(a1), M(x) = wu(a2)
    //     Must NOT drop to `true` because when |U| = 1, |(Array Int U)| = 1 so no distinct `v` exists!
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        Sort* is = th.int_sort();
        Sort* us = th.get_sort(th.declare_sort("U", 0), {}, {});
        Sort* aus = th.get_array_sort(is, us);
        SortSymbol* wsym = th.declare_datatype_symbol("WrapU", 0);
        Sort* ws = th.get_sort(wsym, {}, {});
        std::vector<DataTypeConstructor> ctors(1);
        ctors[0].name = "wu";
        ctors[0].selectors = {"arr"};
        ctors[0].selector_sorts = {aus};
        th.register_datatype_constructors(wsym, {}, std::move(ctors));
        FunctionSymbol* wu_f = th.instantiate_dt_constructor(wsym, 0, {});

        Term* v = th.term(th.declare_fun("v", {}, ws));
        Term* x = th.term(th.declare_fun("x", {}, ws));
        Term* u1 = th.term(th.declare_fun("u1", {}, us));
        Term* u2 = th.term(th.declare_fun("u2", {}, us));
        Term* a1 = th.term(th.get_const_array_fun(aus), u1);
        Term* a2 = th.term(th.get_const_array_fun(aus), u2);
        auto eval = [&](Term* t) -> Term* {
            if (t == v) return th.term(wu_f, a1);
            if (t == x) return th.term(wu_f, a2);
            if (t == u1) return u1;
            if (t == u2) return u2;
            return t;
        };
        std::vector<Term*> fs = {th.mk_not(th.mk_eq(v, x))};
        Term* g = mbp::generalize_model(th, eval, fs, std::array<Term*, 1>{v}, mbp::GenMode::DEFAULT);
        CHECK(g && g != th.false_term());
        CHECK(!term_contains_symbol(g, v));
        CHECK(!term_has_mbp_leak(g));
        // If `g` had dropped to `true`, `(assert (forall ((u U) (w U)) (= u w))) /\ g /\ !(exists v. v != x)`
        // would fail soundness! Check `g` is NOT `true` (actually, in SMT, `exists v. v != x` is equivalent to
        // `exists u1 u2. u1 != u2`, so `g` must not be identically `true` unless `|U| >= 2` is implied!).
        CHECK(g != th.true_term());
    }

    // 6. BV + Array combined projection: (= a2 (store a1 idx val)) /\ (= (bvshl idx #x01) y) /\ (= (select a2 z) out_v)
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        Sort* bv8 = th.get_bitvec_sort(8);
        Sort* as = th.get_array_sort(bv8, bv8);
        Sort* bv2[2] = {bv8, bv8};
        Term* a1 = th.term(th.declare_fun("a1", {}, as));
        Term* a2 = th.term(th.declare_fun("a2", {}, as));
        Term* idx = th.term(th.declare_fun("idx", {}, bv8));
        Term* val = th.term(th.declare_fun("val", {}, bv8));
        Term* y = th.term(th.declare_fun("y", {}, bv8));
        Term* z = th.term(th.declare_fun("z", {}, bv8));
        Term* out_v = th.term(th.declare_fun("out_v", {}, bv8));

        Term* ma1 = th.term(th.get_const_array_fun(as), th.bitvec_const(BigInt(1), 8));
        Term* ma2 = th.term(th.get_store_fun(as), ma1, th.bitvec_const(BigInt(3), 8), th.bitvec_const(BigInt(9), 8));
        auto eval = [&](Term* t) -> Term* {
            if (t == a1) return ma1;
            if (t == a2) return ma2;
            if (t == idx || t == z) return th.bitvec_const(BigInt(3), 8);
            if (t == val || t == out_v) return th.bitvec_const(BigInt(9), 8);
            if (t == y) return th.bitvec_const(BigInt(6), 8);
            return t;
        };
        std::vector<Term*> fs = {
            th.mk_eq(a2, th.term(th.get_store_fun(as), a1, idx, val)),
            th.mk_eq(th.term(th.get_function(smtlib::BVSHL, bv2), idx, th.bitvec_const(BigInt(1), 8)), y),
            th.mk_eq(th.term(th.get_select_fun(as), a2, z), out_v),
        };
        Term* g = mbp::generalize_model(th, eval, fs, std::array<Term*, 2>{a2, idx}, mbp::GenMode::PROJ_LOCAL);
        CHECK(g && g != th.false_term());
        CHECK(!term_contains_symbol(g, a2));
        CHECK(!term_contains_symbol(g, idx));
        CHECK(!term_has_mbp_leak(g));
        // Witness idx = z, a2 = (store a1 z val)
        check_mbp_sound_and_model_true(
            "(declare-const a1 (Array (_ BitVec 8) (_ BitVec 8))) (declare-const val (_ BitVec 8))\n"
            "(declare-const y (_ BitVec 8)) (declare-const z (_ BitVec 8)) (declare-const out_v (_ BitVec 8))",
            "(assert (= a1 ((as const (Array (_ BitVec 8) (_ BitVec 8))) #x01)))"
            "(assert (= val #x09)) (assert (= out_v #x09)) (assert (= z #x03)) (assert (= y #x06))",
            print_term::format_term(g, false),
            "(and (= (bvshl z #x01) y) (= (select (store a1 z val) z) out_v))", "ALL");
    }

    std::cout << "[PASS] test_array_dt_mbp_advanced_soundness\n";
    ++g_passed;
}

static void test_proj_wide_enumeration() {
    Theory th;
    th.set_logic(Logics::value_of("LIA"));
    Sort* is = th.int_sort();
    Sort* i2[2] = {is, is};
    auto* leq_f = th.get_function(smtlib::LEQ, i2);
    auto* geq_f = th.get_function(smtlib::GEQ, i2);

    Term* x = th.term(th.declare_fun("x", {}, is));
    Term* y = th.term(th.declare_fun("y", {}, is));
    Term* e = th.term(th.declare_fun("e", {}, is));

    // Nested disjunction inside conjunction:
    //   (and (or (<= x e) (<= y e)) (or (<= e 10) (<= e (+ x 5))))
    // Model: x = 2, y = 4, e = 5 (ALL 4 disjuncts true in M!)
    // - PROJ_LOCAL takes only branch 1+1: (<= x 10)
    // - PROJ_WIDE MUST enumerate all 4 branches and union them:
    //   (or (<= x 10) (<= y 10) (<= y (+ x 5)) true)!
    //   Wait: branch (<= x e) /\ (<= e (+ x 5)) projects to `true`!
    //   Let's test BOTH a formula that projects to non-trivial strict union AND one that hits `true`!
    {
        Term* f = th.mk_and(
            th.mk_or(th.term(leq_f, x, e), th.term(leq_f, y, e)),
            th.mk_or(th.term(leq_f, e, th.numeral(10, is)), th.term(geq_f, e, th.numeral(0, is))));
        // Wait: (<= x e) /\ (<= e 10) -> (<= x 10)
        //       (<= y e) /\ (<= e 10) -> (<= y 10)
        //       (<= x e) /\ (>= e 0)  -> true!
        auto eval = [&](Term* t) -> Term* {
            if (t == x) return th.numeral(2, is);
            if (t == y) return th.numeral(4, is);
            if (t == e) return th.numeral(5, is);
            return t;
        };
        Term* g_wide = mbp::generalize_model(th, eval, std::array<Term*, 1>{f},
                                             std::array<Term*, 1>{e}, mbp::GenMode::PROJ_WIDE, 16);
        CHECK(g_wide == th.true_term());
    }
    // Non-trivial nested conjunction of disjunctions + IMPLIES where NO branch is `true`:
    //   (and (or (<= x e) (<= y e)) (=> (>= e 0) (<= e 10)) (<= e 20))
    // Wait: if e=5, x=2, y=4:
    //   Branch 1: x<=e /\ e<=10 /\ e<=20 -> x <= 10
    //   Branch 2: y<=e /\ e<=10 /\ e<=20 -> y <= 10
    //   Under x=15, y=4: Branch 1 is FALSE, Branch 2 is TRUE!
    {
        Term* f = th.mk_and(
            th.mk_or(th.term(leq_f, x, e), th.term(leq_f, y, e)),
            th.mk_implies(th.term(geq_f, e, th.numeral(0, is)), th.term(leq_f, e, th.numeral(10, is))));
        auto eval = [&](Term* t) -> Term* {
            if (t == x) return th.numeral(2, is);
            if (t == y) return th.numeral(4, is);
            if (t == e) return th.numeral(5, is);
            return t;
        };
        Term* g_loc = mbp::generalize_model(th, eval, std::array<Term*, 1>{f},
                                            std::array<Term*, 1>{e}, mbp::GenMode::PROJ_LOCAL);
        Term* g_wide = mbp::generalize_model(th, eval, std::array<Term*, 1>{f},
                                             std::array<Term*, 1>{e}, mbp::GenMode::PROJ_WIDE, 16);
        CHECK(g_loc && g_wide && !term_contains_symbol(g_wide, e));
        std::string decls = "(declare-const x Int) (declare-const y Int)";
        // Check soundness of PROJ_WIDE: G_wide => exists e. f
        check_mbp_sound_and_model_true(
            decls, "(assert (= x 2)) (assert (= y 4))",
            print_term::format_term(g_wide, false),
            "(exists ((e Int)) (and (or (<= x e) (<= y e)) (=> (>= e 0) (<= e 10))))", "LIA");
        // Check strictly wider than PROJ_LOCAL: point (x=15, y=4) satisfies G_wide (via branch y<=e<=10)
        // while failing G_local (branch x<=e<=10)!
        std::ostringstream wide_chk;
        wide_chk << "(set-logic LIA)\n" << decls
                 << "\n(assert (= x 15)) (assert (= y 4))\n(assert "
                 << print_term::format_term(g_wide, false) << ")\n(check-sat)\n";
        CHECK(trim(run_smt2(wide_chk.str())) == "sat");
    }

    std::cout << "[PASS] test_proj_wide_enumeration\n";
    ++g_passed;
}

static void test_randomized_mbp_property_soundness() {
    // Deterministic xorshift64 PRNG testing 30 randomized 4-bit BV cubes (even/odd mul,
    // shifts, masks, mixed signed/unsigned bounds, affine-offset bounds, disequalities)
    // and 20 randomized LIA cubes with EXACT SMT soundness & model-preservation checks!
    uint64_t rng = 0x9e3779b97f4a7c15ULL;
    auto next_u64 = [&]() -> uint64_t {
        rng ^= rng << 13;
        rng ^= rng >> 7;
        rng ^= rng << 17;
        return rng;
    };

    // --- 30 Randomized 4-bit BV cubes ---
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        Sort* bv4 = th.get_bitvec_sort(4);
        Sort* s2[2] = {bv4, bv4};
        Term* v = th.term(th.declare_fun("v", {}, bv4));
        Term* x = th.term(th.declare_fun("x", {}, bv4));
        Term* y = th.term(th.declare_fun("y", {}, bv4));
        Term* z = th.term(th.declare_fun("z", {}, bv4));
        const std::string decl4 =
            "(declare-const x (_ BitVec 4)) (declare-const y (_ BitVec 4)) (declare-const z (_ BitVec 4))";

        auto to_s4 = [](uint64_t u) -> int { return u >= 8 ? static_cast<int>(u) - 16 : static_cast<int>(u); };

        for (int trial = 0; trial < 30; ++trial) {
            uint64_t mv = next_u64() & 15ULL;
            uint64_t mx = next_u64() & 15ULL;
            uint64_t my = next_u64() & 15ULL;
            uint64_t mz = next_u64() & 15ULL;
            auto eval = [&](Term* t) -> Term* {
                if (t == v) return th.bitvec_const(BigInt(mv), 4);
                if (t == x) return th.bitvec_const(BigInt(mx), 4);
                if (t == y) return th.bitvec_const(BigInt(my), 4);
                if (t == z) return th.bitvec_const(BigInt(mz), 4);
                return t;
            };

            std::vector<Term*> lits;
            int mode = trial % 5;
            if (mode == 0) {
                // Even/odd mul + bound
                uint64_t c = ((next_u64() % 14ULL) + 2ULL); // 2..15
                my = (c * mv) & 15ULL;
                lits.push_back(th.mk_eq(
                    th.term(th.get_function(smtlib::BVMUL, s2), th.bitvec_const(BigInt(c), 4), v), y));
            } else if (mode == 1) {
                // Constant shift (bvshl / bvlshr / bvashr)
                uint64_t sh = (next_u64() % 3ULL) + 1ULL; // 1..3
                int kind = static_cast<int>(next_u64() % 3ULL);
                if (kind == 0) {
                    my = (mv << sh) & 15ULL;
                    lits.push_back(th.mk_eq(
                        th.term(th.get_function(smtlib::BVSHL, s2), v, th.bitvec_const(BigInt(sh), 4)), y));
                } else if (kind == 1) {
                    my = mv >> sh;
                    lits.push_back(th.mk_eq(
                        th.term(th.get_function(smtlib::BVLSHR, s2), v, th.bitvec_const(BigInt(sh), 4)), y));
                } else {
                    int sv = to_s4(mv);
                    my = static_cast<uint64_t>(sv >> sh) & 15ULL;
                    lits.push_back(th.mk_eq(
                        th.term(th.get_function(smtlib::BVASHR, s2), v, th.bitvec_const(BigInt(sh), 4)), y));
                }
            } else if (mode == 2) {
                // Constant mask bvand / bvor
                uint64_t mask = (next_u64() % 14ULL) + 1ULL; // 1..14
                if (next_u64() & 1ULL) {
                    my = mv & mask;
                    lits.push_back(th.mk_eq(
                        th.term(th.get_function(smtlib::BVAND, s2), th.bitvec_const(BigInt(mask), 4), v), y));
                } else {
                    my = mv | mask;
                    lits.push_back(th.mk_eq(
                        th.term(th.get_function(smtlib::BVOR, s2), th.bitvec_const(BigInt(mask), 4), v), y));
                }
            } else if (mode == 3) {
                // Mixed signed + unsigned bounds + disequality
                if (mx <= mv) lits.push_back(th.term(th.get_function(smtlib::BVULE, s2), x, v));
                else          lits.push_back(th.term(th.get_function(smtlib::BVULT, s2), v, x));
                if (to_s4(my) <= to_s4(mv)) lits.push_back(th.term(th.get_function(smtlib::BVSLE, s2), y, v));
                else                        lits.push_back(th.term(th.get_function(smtlib::BVSLT, s2), v, y));
                if (mv != mz) lits.push_back(th.mk_not(th.mk_eq(v, z)));
            } else {
                // Affine-offset unsigned + signed bounds
                uint64_t off = (next_u64() % 15ULL) + 1ULL;
                Term* v_off = th.term(th.get_function(smtlib::BVADD, s2), v, th.bitvec_const(BigInt(off), 4));
                uint64_t lhs_u = (mv + off) & 15ULL;
                if (lhs_u <= mx) lits.push_back(th.term(th.get_function(smtlib::BVULE, s2), v_off, x));
                else             lits.push_back(th.term(th.get_function(smtlib::BVULT, s2), x, v_off));
                if (to_s4(lhs_u) <= to_s4(my)) lits.push_back(th.term(th.get_function(smtlib::BVSLE, s2), v_off, y));
                else                           lits.push_back(th.term(th.get_function(smtlib::BVSLT, s2), y, v_off));
            }
            // Add an extra true bound on `v` vs `z` for coupling!
            if (trial % 2 == 0) {
                if (mv <= mz) lits.push_back(th.term(th.get_function(smtlib::BVULE, s2), v, z));
                else          lits.push_back(th.term(th.get_function(smtlib::BVUGT, s2), v, z));
            } else {
                if (to_s4(mv) <= to_s4(mz)) lits.push_back(th.term(th.get_function(smtlib::BVSLE, s2), v, z));
                else                        lits.push_back(th.term(th.get_function(smtlib::BVSGT, s2), v, z));
            }

            std::vector<Term*> out;
            CHECK(mbp::project_bv_cube(th, eval, lits, {v}, out));
            for (Term* l : out) { CHECK(!term_contains_symbol(l, v)); CHECK(!term_has_mbp_leak(l)); }

            // Exact 16-way QE over 4-bit BV!
            std::ostringstream qe;
            qe << "(or";
            for (uint64_t val = 0; val < 16; ++val) {
                Term* vc = th.bitvec_const(BigInt(val), 4);
                qe << " (and";
                for (Term* l : lits) {
                    Term* sl = transform_term(th, l, [&](Term* t) { return t == v ? vc : t; });
                    qe << " " << print_term::format_term(sl, false);
                }
                qe << ")";
            }
            qe << ")";

            std::ostringstream mass;
            mass << "(assert (= x (_ bv" << mx << " 4))) (assert (= y (_ bv" << my
                 << " 4))) (assert (= z (_ bv" << mz << " 4)))";
            check_mbp_sound_and_model_true(decl4, mass.str(), format_cube_conj(out), qe.str(), "QF_BV");
        }
    }

    // --- 20 Randomized LIA cubes ---
    {
        Theory th;
        th.set_logic(Logics::value_of("LIA"));
        Sort* is = th.int_sort();
        Sort* i2[2] = {is, is};
        Term* x = th.term(th.declare_fun("x", {}, is));
        Term* y = th.term(th.declare_fun("y", {}, is));
        Term* e = th.term(th.declare_fun("e", {}, is));
        const std::string decl_lia = "(declare-const x Int) (declare-const y Int)";

        for (int trial = 0; trial < 20; ++trial) {
            int64_t mx = static_cast<int64_t>(next_u64() % 11ULL) - 5;
            int64_t my = static_cast<int64_t>(next_u64() % 11ULL) - 5;
            int64_t me = static_cast<int64_t>(next_u64() % 11ULL) - 5;
            auto eval = [&](Term* t) -> Term* {
                if (t == x) return th.numeral(mx, is);
                if (t == y) return th.numeral(my, is);
                if (t == e) return th.numeral(me, is);
                return t;
            };
            std::vector<Term*> lits;
            struct LiaIneq { int64_t ce, cx, cy, rhs; };
            std::vector<LiaIneq> ineqs;
            int64_t L = 1;
            auto gcd64 = [](int64_t a, int64_t b) {
                a = a < 0 ? -a : a;
                b = b < 0 ? -b : b;
                while (b != 0) { int64_t t = a % b; a = b; b = t; }
                return a;
            };
            for (int k = 0; k < 4; ++k) {
                int64_t ce = static_cast<int64_t>((next_u64() % 3ULL) + 1ULL);
                if (next_u64() & 1ULL) ce = -ce;
                int64_t cx = static_cast<int64_t>(next_u64() % 5ULL) - 2;
                int64_t cy = static_cast<int64_t>(next_u64() % 5ULL) - 2;
                int64_t val = ce * me + cx * mx + cy * my;
                int64_t rhs = val + static_cast<int64_t>(next_u64() % 4ULL);
                ineqs.push_back(LiaIneq{ce, cx, cy, rhs});
                int64_t ace = ce < 0 ? -ce : ce;
                L = (L / gcd64(L, ace)) * ace;
                Term* lhs = th.term(th.get_function(smtlib::PLUS, i2),
                                    th.term(th.get_function(smtlib::MUL, i2), th.numeral(ce, is), e),
                                    th.term(th.get_function(smtlib::PLUS, i2),
                                            th.term(th.get_function(smtlib::MUL, i2), th.numeral(cx, is), x),
                                            th.term(th.get_function(smtlib::MUL, i2), th.numeral(cy, is), y)));
                lits.push_back(th.term(th.get_function(smtlib::LEQ, i2), lhs, th.numeral(rhs, is)));
            }
            std::vector<Term*> out;
            CHECK(mbp::project_lia_cube(th, eval, lits, {e}, out));
            for (Term* l : out) { CHECK(!term_contains_symbol(l, e)); CHECK(!term_has_mbp_leak(l)); }

            // Build exact quantifier-free Cooper QE formula over (x, y) for `exists e in Z. /\ ineqs`!
            auto fmt_lin = [&](int64_t ax, int64_t ay, int64_t c) -> std::string {
                Term* t = th.term(th.get_function(smtlib::PLUS, i2),
                                  th.term(th.get_function(smtlib::MUL, i2), th.numeral(ax, is), x),
                                  th.term(th.get_function(smtlib::PLUS, i2),
                                          th.term(th.get_function(smtlib::MUL, i2), th.numeral(ay, is), y),
                                          th.numeral(c, is)));
                return print_term::format_term(t, false);
            };
            std::vector<std::tuple<int64_t, int64_t, int64_t>> lbs, ubs;
            for (const auto& iq : ineqs) {
                int64_t ace = iq.ce < 0 ? -iq.ce : iq.ce;
                int64_t m = L / ace;
                if (iq.ce > 0) {
                    // L*e <= m*(rhs - cx*x - cy*y)
                    ubs.emplace_back(-m * iq.cx, -m * iq.cy, m * iq.rhs);
                } else {
                    // L*e >= m*(cx*x + cy*y - rhs)
                    lbs.emplace_back(m * iq.cx, m * iq.cy, -m * iq.rhs);
                }
            }
            std::string qe_str;
            if (lbs.empty() || ubs.empty()) {
                qe_str = "true";
            } else {
                std::ostringstream qe;
                qe << "(or";
                for (const auto& [lx, ly, lc] : lbs) {
                    for (int64_t r = 0; r < L; ++r) {
                        std::string w_s = fmt_lin(lx, ly, lc + r);
                        qe << " (and";
                        if (L > 1) qe << " ((_ divisible " << L << ") " << w_s << ")";
                        for (const auto& [lx2, ly2, lc2] : lbs) {
                            qe << " (<= " << fmt_lin(lx2, ly2, lc2) << " " << w_s << ")";
                        }
                        for (const auto& [ux, uy, uc] : ubs) {
                            qe << " (<= " << w_s << " " << fmt_lin(ux, uy, uc) << ")";
                        }
                        qe << ")";
                    }
                }
                qe << ")";
                qe_str = qe.str();
            }
            std::ostringstream mass;
            mass << "(assert (= x " << print_term::format_term(th.numeral(mx, is), false)
                 << ")) (assert (= y " << print_term::format_term(th.numeral(my, is), false) << "))";
            check_mbp_sound_and_model_true(decl_lia, mass.str(), format_cube_conj(out), qe_str, "QF_LIA");
        }
    }

    std::cout << "[PASS] test_randomized_mbp_property_soundness\n";
    ++g_passed;
}

static void test_qsat_solver() {
    // 1. Closed ForAll-Exists LIA (SAT & UNSAT) via HelixSolver (:qsat-solver on and auto)
    {
        const std::string fa_ex_sat = R"(
            (set-logic LIA)
            (assert (forall ((x Int)) (exists ((y Int)) (> y x))))
            (check-sat)
        )";
        CHECK(trim(run_smt2(fa_ex_sat, {{":qsat-solver", "on"}, {":ef-solver", "off"}})) == "sat");
        CHECK(trim(run_smt2(fa_ex_sat, {{":qsat-solver", "auto"}})) == "sat");

        const std::string fa_ex_unsat = R"(
            (set-logic LIA)
            (assert (forall ((x Int)) (exists ((y Int)) (and (> y x) (< y (+ x 1))))))
            (check-sat)
        )";
        CHECK(trim(run_smt2(fa_ex_unsat, {{":qsat-solver", "on"}, {":ef-solver", "off"}})) == "unsat");

        // Divisibility-sensitive ForAll-Exists LIA:
        // forall x. exists y. 9 <= x + 2y <= 10 is SAT (always hits 9 or 10),
        // while forall x. exists y. x + 2y = 10 is UNSAT (odd x fails).
        const std::string div_sat = R"(
            (set-logic LIA)
            (assert (forall ((x Int)) (exists ((y Int)) (and (<= (+ x (* 2 y)) 10) (>= (+ x (* 2 y)) 9)))))
            (check-sat)
        )";
        CHECK(trim(run_smt2(div_sat, {{":qsat-solver", "on"}, {":ef-solver", "off"}})) == "sat");

        const std::string div_unsat = R"(
            (set-logic LIA)
            (assert (forall ((x Int)) (exists ((y Int)) (= (+ x (* 2 y)) 10))))
            (check-sat)
        )";
        CHECK(trim(run_smt2(div_unsat, {{":qsat-solver", "on"}, {":ef-solver", "off"}})) == "unsat");
    }

    // 2. 3-alternation Exists-ForAll-Exists LIA with free constant + model verification
    {
        const std::string eae_sat = R"(
            (set-logic LIA)
            (set-option :produce-models true)
            (declare-const a Int)
            (assert (forall ((x Int)) (exists ((y Int)) (and (<= x y) (<= y (+ x a))))))
            (assert (<= a 0))
            (check-sat)
            (get-value (a))
        )";
        std::string out = trim(run_smt2(eae_sat, {{":qsat-solver", "on"}, {":ef-solver", "off"}}));
        CHECK(out.find("sat") != std::string::npos);
        CHECK(out.find("(a 0)") != std::string::npos);

        const std::string eae_unsat = R"(
            (set-logic LIA)
            (declare-const a Int)
            (assert (forall ((x Int)) (exists ((y Int)) (and (<= x y) (<= y (+ x a))))))
            (assert (< a 0))
            (check-sat)
        )";
        CHECK(trim(run_smt2(eae_unsat, {{":qsat-solver", "on"}, {":ef-solver", "off"}})) == "unsat");
    }

    // 3. 3-alternation ForAll-Exists-ForAll LRA & 4-alternation Exists-ForAll-Exists-ForAll LIA
    {
        const std::string fef_lra_sat = R"(
            (set-logic LRA)
            (assert (forall ((x Real))
                      (exists ((y Real))
                        (forall ((z Real))
                          (=> (and (>= z 0.0) (<= z 1.0)) (> (+ y z) x))))))
            (check-sat)
        )";
        CHECK(trim(run_smt2(fef_lra_sat, {{":qsat-solver", "on"}, {":ef-solver", "off"}})) == "sat");

        const std::string fef_lra_unsat = R"(
            (set-logic LRA)
            (assert (forall ((x Real))
                      (exists ((y Real))
                        (forall ((z Real))
                          (=> (and (>= z 0.0) (<= z 1.0))
                              (and (> (+ y z) x) (< (+ y z) (+ x 0.5))))))))
            (check-sat)
        )";
        CHECK(trim(run_smt2(fef_lra_unsat, {{":qsat-solver", "on"}, {":ef-solver", "off"}})) == "unsat");

        // 4-alternation: exists k. forall x. exists y. forall z. (0<=z<=2 => x+k <= y+z <= x+5)
        // True iff k <= 3 (witness y = x + 3).
        const std::string efef_lia_sat = R"(
            (set-logic LIA)
            (set-option :produce-models true)
            (declare-const k Int)
            (assert (>= k 3))
            (assert (forall ((x Int))
                      (exists ((y Int))
                        (forall ((z Int))
                          (=> (and (<= 0 z) (<= z 2))
                              (and (<= (+ x k) (+ y z)) (<= (+ y z) (+ x 5))))))))
            (check-sat)
            (get-value (k))
        )";
        std::string out = trim(run_smt2(efef_lia_sat, {{":qsat-solver", "on"}, {":ef-solver", "off"}}));
        CHECK(out.find("sat") != std::string::npos);
        CHECK(out.find("(k 3)") != std::string::npos);

        const std::string efef_lia_unsat = R"(
            (set-logic LIA)
            (declare-const k Int)
            (assert (>= k 4))
            (assert (forall ((x Int))
                      (exists ((y Int))
                        (forall ((z Int))
                          (=> (and (<= 0 z) (<= z 2))
                              (and (<= (+ x k) (+ y z)) (<= (+ y z) (+ x 5))))))))
            (check-sat)
        )";
        CHECK(trim(run_smt2(efef_lia_unsat, {{":qsat-solver", "on"}, {":ef-solver", "off"}})) == "unsat");
    }

    // 4. BitVec ForAll-Exists & Exists-ForAll-Exists via QSAT
    {
        const std::string bv_sat = R"(
            (set-logic ALL)
            (set-option :produce-models true)
            (declare-const c (_ BitVec 8))
            (assert (= c #x5a))
            (assert (forall ((x (_ BitVec 8))) (exists ((y (_ BitVec 8))) (= (bvadd x y) c))))
            (check-sat)
            (get-value (c))
        )";
        std::string out = trim(run_smt2(bv_sat, {{":qsat-solver", "on"}, {":ef-solver", "off"}}));
        CHECK(out.find("sat") != std::string::npos);
        CHECK(out.find("#x5a") != std::string::npos ||
              out.find("bv90") != std::string::npos ||
              out.find("#b01011010") != std::string::npos);

        const std::string bv_unsat = R"(
            (set-logic ALL)
            (assert (forall ((x (_ BitVec 4))) (exists ((y (_ BitVec 4))) (bvult y x))))
            (check-sat)
        )";
        CHECK(trim(run_smt2(bv_unsat, {{":qsat-solver", "on"}, {":ef-solver", "off"}})) == "unsat");
    }

    // 5. Array+LIA and Datatype+LIA ForAll-Exists via QSAT
    {
        const std::string arr_sat = R"(
            (set-logic ALL)
            (assert (forall ((a (Array Int Int)) (i Int))
                      (exists ((b (Array Int Int)))
                        (and (= (select b i) (+ (select a i) 1))
                             (= (select b (+ i 1)) (select a (+ i 1)))))))
            (check-sat)
        )";
        CHECK(trim(run_smt2(arr_sat, {{":qsat-solver", "on"}, {":ef-solver", "off"}})) == "sat");

        const std::string arr_unsat = R"(
            (set-logic ALL)
            (assert (forall ((a (Array Int Int)) (i Int))
                      (exists ((b (Array Int Int)))
                        (and (= b a) (= (select b i) (+ (select a i) 1))))))
            (check-sat)
        )";
        CHECK(trim(run_smt2(arr_unsat, {{":qsat-solver", "on"}, {":ef-solver", "off"}})) == "unsat");

        const std::string dt_sat = R"(
            (set-logic ALL)
            (declare-datatypes ((Pair 0)) (((mkp (fst Int) (snd Int)))))
            (assert (forall ((p Pair))
                      (exists ((q Pair))
                        (and (> (fst q) (fst p)) (= (snd q) (snd p))))))
            (check-sat)
        )";
        CHECK(trim(run_smt2(dt_sat, {{":qsat-solver", "on"}, {":ef-solver", "off"}})) == "sat");

        const std::string dt_unsat = R"(
            (set-logic ALL)
            (declare-datatypes ((List 0)) (((nil) (cons (hd Int) (tl List)))))
            (assert (forall ((l List))
                      (exists ((k Int))
                        (and ((_ is cons) l) (= (hd l) k)))))
            (check-sat)
        )";
        CHECK(trim(run_smt2(dt_unsat, {{":qsat-solver", "on"}, {":ef-solver", "off"}})) == "unsat");
    }

    // 6. Direct QsatSolver API: bound UF rejected, ground UF Ackermannized (flat + nested + congruence + model!)
    {
        Theory th;
        th.set_logic(Logics::value_of("UFLIA"));
        Sort* is = th.int_sort();
        FunctionSymbol* f = th.declare_fun("uf_f", std::span<Sort* const>(&is, 1), is);
        TermVariable* xv = th.create_term_variable("x", is);
        Term* qf = th.forall(std::span<TermVariable* const>(&xv, 1),
                             th.mk_eq(th.term(f, xv), xv));
        DefaultLogger log;
        ef::QsatSolver qs(th, log);
        Term* arr[1] = {qf};
        CHECK(qs.solve(arr) == ef::QsatResult::UNSUPPORTED);

        // Ground UF SAT with 3-alternation + model extraction `(get-value ((f a)))` & `(get-model)`
        const std::string guf_sat = R"(
            (set-logic UFLIA)
            (set-option :produce-models true)
            (declare-fun f (Int) Int)
            (declare-const a Int)
            (assert (= a 2))
            (assert (= (f a) 7))
            (assert (forall ((x Int)) (exists ((y Int)) (= (+ x y) (f a)))))
            (check-sat)
            (get-value (a (f a)))
            (get-model)
        )";
        std::string out = trim(run_smt2(guf_sat, {{":qsat-solver", "on"}, {":ef-solver", "off"}}));
        CHECK(out.find("sat") != std::string::npos);
        CHECK(out.find("((f a) 7)") != std::string::npos);
        CHECK(out.find("define-fun f") != std::string::npos);

        // Ground UF Ackermann congruence UNSAT: a = b => f(a) = f(b), contradicting y + f(a) = x /\ y + f(b) = x + 1
        const std::string guf_cong_unsat = R"(
            (set-logic UFLIA)
            (declare-fun f (Int) Int)
            (declare-const a Int)
            (declare-const b Int)
            (assert (= a b))
            (assert (forall ((x Int))
                      (exists ((y Int))
                        (and (= (+ y (f a)) x) (= (+ y (f b)) (+ x 1))))))
            (check-sat)
        )";
        CHECK(trim(run_smt2(guf_cong_unsat, {{":qsat-solver", "on"}, {":ef-solver", "off"}})) == "unsat");

        // Nested ground UF Ackermann congruence UNSAT: g(a) = b => f(g(a)) = f(b)
        const std::string guf_nested_unsat = R"(
            (set-logic UFLIA)
            (declare-fun f (Int) Int)
            (declare-fun g (Int) Int)
            (declare-const a Int)
            (declare-const b Int)
            (assert (= (g a) b))
            (assert (forall ((x Int))
                      (exists ((y Int))
                        (and (= (+ y (f (g a))) x) (= (+ y (f b)) (+ x 1))))))
            (check-sat)
        )";
        CHECK(trim(run_smt2(guf_nested_unsat, {{":qsat-solver", "on"}, {":ef-solver", "off"}})) == "unsat");

        // Nested ground UF SAT when g(a) != b is allowed (distinct f(g(a)) and f(b)!)
        const std::string guf_nested_sat = R"(
            (set-logic UFLIA)
            (set-option :produce-models true)
            (declare-fun f (Int) Int)
            (declare-fun g (Int) Int)
            (declare-const a Int)
            (declare-const b Int)
            (assert (forall ((x Int))
                      (exists ((y Int))
                        (and (= (+ y (f (g a))) x) (= (+ y (f b)) (+ x 1))))))
            (check-sat)
            (get-value (a b (g a) (f (g a)) (f b)))
            (get-model)
        )";
        std::string nout = trim(run_smt2(guf_nested_sat, {{":qsat-solver", "on"}, {":ef-solver", "off"}}));
        CHECK(nout.find("sat") != std::string::npos);
        CHECK(nout.find("define-fun f") != std::string::npos);
        CHECK(nout.find("define-fun g") != std::string::npos);
    }

    // Regression (smtfuzz R7 LIA s1127676): EfSolver::eval_with_map must handle abs/div/mod/to_int/is_int/BV
    {
        const std::string ef_abs_lia = R"(
            (set-logic LIA)
            (set-option :produce-models true)
            (set-option :model-check-mode true)
            (declare-const v1 Bool) (declare-const v2 Bool) (declare-const v3 Bool)
            (declare-const v5 Bool) (declare-const v8 Bool) (declare-const v16 Bool)
            (declare-const i0 Int) (declare-const i6 Int)
            (assert v1) (assert v2) (assert v3)
            (assert (not (forall ((q5 Bool) (q6 Int) (q7 Bool))
              (=> (xor (< 61 61) v2 v1 v5 v3) (> q6 911)))))
            (assert (= v5 (= (+ 264 35 3 58) 264) (= 3 221) v16
              (distinct (+ 51 i0 35 (+ 3 i6 51 35)) (+ 3 (abs 51) (abs 51)))
              (> i0 58) (distinct (+ 51 58) i6 (+ 3 i6 51 35) 911 51)))
            (assert (forall ((q9 Int) (q10 Bool) (q11 Bool)) (=> (not v8) (<= q9 3))))
            (check-sat)
        )";
        CHECK(trim(run_smt2(ef_abs_lia, {{":ef-solver", "on"}})) == "sat");

        const std::string ef_divmod_lia = R"(
            (set-logic LIA)
            (set-option :produce-models true)
            (set-option :model-check-mode true)
            (declare-const x Int)
            (assert (= (abs (- x 7)) 2))
            (assert (= (div x 3) 3))
            (assert (= (mod x 3) 0))
            (assert (forall ((y Int)) (or (< y 0) (>= (+ x y) 9))))
            (check-sat)
        )";
        CHECK(trim(run_smt2(ef_divmod_lia, {{":ef-solver", "on"}})) == "sat");
    }

    // Regression (yinyang opfuzz Y2): EfSolver must reject nonlinear multiplication
    // on ALL/NIA instead of mapping ALL -> QF_LIRA and throwing a logic error.
    {
        const std::string nl_all = R"(
            (declare-const a0 Int)
            (declare-const b0 Int)
            (declare-const r1 Int)
            (declare-const r2 Int)
            (declare-const r3 Int)
            (assert (distinct a0 12))
            (assert (= b0 9))
            (assert (>= r1 0))
            (assert (< r1 b0))
            (assert (exists ((q Int)) (= (+ r1 (* b0 q)) a0)))
            (assert (>= r2 0))
            (assert (< r2 r1))
            (assert (forall ((q Int)) (= (+ r2 (* r1 q)) b0)))
            (assert (>= r3 0))
            (assert (< r3 r2))
            (assert (exists ((q Int)) (= (+ r3 (* r2 q)) r1)))
            (check-sat)
        )";
        std::string r = trim(run_smt2(nl_all, {{":ef-solver", "on"}}));
        CHECK(r.find("(error") == std::string::npos);
        CHECK(r == "unsat");
    }

    std::cout << "[PASS] test_qsat_solver\n";
    ++g_passed;
}

int run_mbp_ef_tests() {
    test_lra_mbp();
    test_lia_mbp();
    test_ef_solver();
    test_qsat_solver();
    test_array_mbp();
    test_dt_mbp();
    test_bv_mbp();
    test_multitheory_generalize_model();
    test_bv_mbp_advanced_soundness();
    test_array_dt_mbp_advanced_soundness();
    test_proj_wide_enumeration();
    test_randomized_mbp_property_soundness();
    std::cout << "All " << g_passed << " mbp/ef tests passed!\n";
    return 0;
}
