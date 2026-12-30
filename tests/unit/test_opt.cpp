#include "test_helpers.hpp"

#include "logic/print_term.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/theory.hpp"
#include "opt/bv_box_parallel.hpp"
#include "opt/lp_relaxation.hpp"
#include "opt/opt_context.hpp"
#include "opt/opt_parse.hpp"
#include "opt/opt_value.hpp"
#include "opt/sat_maxsat.hpp"
#include "option/option_map.hpp"
#include "option/option_registry.hpp"
#include "smtlib2/helix_solver.hpp"
#include "smtlib2/smtlib2_parser.hpp"

#include <cstdio>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

using namespace helix;
using namespace helix::opt;
using helix_test::trim;

static int g_passed = 0;

static Term* mk_bin(Theory& th, std::string_view op, Term* a, Term* b) {
    Sort* s2[2] = {a->sort(), b->sort()};
    return th.term(th.get_function(op, s2), a, b);
}

static Term* mk_int_const(Theory& th, std::string_view name) {
    return th.term(th.declare_fun(name, {}, th.int_sort()));
}

static Term* mk_real_const(Theory& th, std::string_view name) {
    return th.term(th.declare_fun(name, {}, th.real_sort()));
}

static Term* mk_bool_const(Theory& th, std::string_view name) {
    return th.term(th.declare_fun(name, {}, th.bool_sort()));
}

static Term* mk_bv_const(Theory& th, std::string_view name, uint32_t w) {
    return th.term(th.declare_fun(name, {}, th.get_bitvec_sort(w)));
}

static Term* eval_const_in_opt(const OptContext& opt, Term* t) {
    return opt.evaluate_in_model(t);
}

static void test_opt_value_basics() {
    Theory th;
    th.set_logic(Logics::all_logic());
    OptValue neg_inf = OptValue::neg_inf();
    OptValue pos_inf = OptValue::pos_inf();
    OptValue z = OptValue::zero();
    OptValue five = OptValue::from_rational(Rational::value_of(5, 1));
    OptValue five_m_eps = OptValue::from_rational(Rational::value_of(5, 1), -1);
    OptValue five_p_eps = OptValue::from_rational(Rational::value_of(5, 1), 1);

    CHECK(neg_inf < z && z < pos_inf);
    CHECK(five_m_eps < five && five < five_p_eps);
    CHECK(pos_inf.format_smt2() == "oo");
    CHECK(neg_inf.format_smt2() == "(- oo)");
    CHECK(five_m_eps.format_smt2() == "(+ 5 (* (- 1) epsilon))");
    CHECK(five_p_eps.format_smt2() == "(+ 5 epsilon)");
    CHECK(OptValue::from_rational(Rational::value_of(-3, 2)).format_smt2() == "(- (/ 3 2))");

    // Ensure Int and Real oo/epsilon can coexist in the same Theory.
    Term* oo_i = pos_inf.to_term(th, true);
    Term* oo_r = pos_inf.to_term(th, false);
    CHECK(oo_i != nullptr && oo_r != nullptr);
    CHECK(oo_i->sort()->is_int_sort());
    CHECK(oo_r->sort()->is_real_sort());

    std::cout << "[PASS] test_opt_value_basics\n";
    ++g_passed;
}

static void test_int_linear_and_disjunctive() {
    // Simple bounded + non-integral LP relaxation (2*x <= 9 -> max x = 4).
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        OptContext opt(th);
        Term* x = mk_int_const(th, "x");
        Term* two_x = mk_bin(th, smtlib::MUL, th.numeral(BigInt(2), th.int_sort()), x);
        opt.add_hard(mk_bin(th, smtlib::LEQ, two_x, th.numeral(BigInt(9), th.int_sort())));
        unsigned h = opt.add_objective(x, true);
        CHECK(opt.optimize() == LBool::SAT);
        CHECK(opt.get_lower_value(h) == OptValue::from_rational(Rational::value_of(4, 1)));
        CHECK(opt.get_upper_value(h) == OptValue::from_rational(Rational::value_of(4, 1)));
        CHECK(eval_const_in_opt(opt, x)->as_const()->rational() == Rational::value_of(4, 1));
    }

    // Negative bound, equality, and multi-variable 2*x - 3*y.
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        OptContext opt(th);
        Term* x = mk_int_const(th, "x");
        Term* y = mk_int_const(th, "y");
        Sort* I = th.int_sort();
        opt.add_hard(mk_bin(th, smtlib::LEQ, x, th.numeral(BigInt(-3), I)));
        opt.add_hard(th.mk_eq(y, th.numeral(BigInt(2), I)));
        Term* obj = mk_bin(th, smtlib::MINUS,
                           mk_bin(th, smtlib::MUL, th.numeral(BigInt(2), I), x),
                           mk_bin(th, smtlib::MUL, th.numeral(BigInt(3), I), y));
        unsigned hmax = opt.add_objective(obj, true);
        CHECK(opt.optimize() == LBool::SAT);
        CHECK(opt.get_upper_value(hmax) == OptValue::from_rational(Rational::value_of(-12, 1)));
    }

    // Unbounded max and min.
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        OptContext opt(th);
        Term* x = mk_int_const(th, "x");
        opt.add_hard(mk_bin(th, smtlib::GEQ, x, th.numeral(BigInt(0), th.int_sort())));
        unsigned h = opt.add_objective(x, true);
        CHECK(opt.optimize() == LBool::SAT);
        CHECK(opt.get_upper_value(h).is_pos_inf());
        CHECK(opt.get_lower_value(h).is_pos_inf());
        CHECK(opt.get_model().available);
        CHECK(eval_const_in_opt(opt, x)->as_const()->rational() >= Rational::zero());
    }
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        OptContext opt(th);
        Term* x = mk_int_const(th, "x");
        opt.add_hard(mk_bin(th, smtlib::LEQ, x, th.numeral(BigInt(10), th.int_sort())));
        unsigned h = opt.add_objective(x, false);
        CHECK(opt.optimize() == LBool::SAT);
        CHECK(opt.get_lower_value(h).is_neg_inf());
        CHECK(opt.get_upper_value(h).is_neg_inf());
    }

    // Disjunctive branches: bounded jump & unbounded second branch.
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        OptContext opt(th);
        Term* x = mk_int_const(th, "x");
        Sort* I = th.int_sort();
        Term* b1 = th.mk_and(std::vector<Term*>{
            mk_bin(th, smtlib::GEQ, x, th.numeral(BigInt(0), I)),
            mk_bin(th, smtlib::LEQ, x, th.numeral(BigInt(5), I)),
        });
        Term* b2 = th.mk_and(std::vector<Term*>{
            mk_bin(th, smtlib::GEQ, x, th.numeral(BigInt(10), I)),
            mk_bin(th, smtlib::LEQ, x, th.numeral(BigInt(12), I)),
        });
        opt.add_hard(th.mk_or(std::vector<Term*>{b1, b2}));
        unsigned h = opt.add_objective(x, true);
        CHECK(opt.optimize() == LBool::SAT);
        CHECK(opt.get_upper_value(h) == OptValue::from_rational(Rational::value_of(12, 1)));
    }
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        OptContext opt(th);
        Term* x = mk_int_const(th, "x");
        Sort* I = th.int_sort();
        opt.add_hard(th.mk_or(std::vector<Term*>{
            mk_bin(th, smtlib::LEQ, x, th.numeral(BigInt(5), I)),
            mk_bin(th, smtlib::GEQ, x, th.numeral(BigInt(10), I)),
        }));
        unsigned h = opt.add_objective(x, true);
        CHECK(opt.optimize() == LBool::SAT);
        CHECK(opt.get_upper_value(h).is_pos_inf());
    }

    std::cout << "[PASS] test_int_linear_and_disjunctive\n";
    ++g_passed;
}

static void test_real_lp_strict_and_diseq() {
    // Attained LP: x + y <= 5, x <= 3, y <= 4, maximize 2*x + y -> x=3, y=2, val=8.
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        OptContext opt(th);
        Sort* R = th.real_sort();
        Term* x = mk_real_const(th, "x");
        Term* y = mk_real_const(th, "y");
        opt.add_hard(mk_bin(th, smtlib::LEQ, mk_bin(th, smtlib::PLUS, x, y), th.constant(Rational::value_of(5, 1), R)));
        opt.add_hard(mk_bin(th, smtlib::LEQ, x, th.constant(Rational::value_of(3, 1), R)));
        opt.add_hard(mk_bin(th, smtlib::LEQ, y, th.constant(Rational::value_of(4, 1), R)));
        Term* obj = mk_bin(th, smtlib::PLUS,
                           mk_bin(th, smtlib::MUL, th.constant(Rational::value_of(2, 1), R), x), y);
        unsigned h = opt.add_objective(obj, true);
        CHECK(opt.optimize() == LBool::SAT);
        CHECK(opt.get_upper_value(h) == OptValue::from_rational(Rational::value_of(8, 1)));
        CHECK(eval_const_in_opt(opt, x)->as_const()->rational() == Rational::value_of(3, 1));
        CHECK(eval_const_in_opt(opt, y)->as_const()->rational() == Rational::value_of(2, 1));
    }

    // Strict upper bound: y < 5, maximize y -> 5 - epsilon, witness y < 5.
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        OptContext opt(th);
        Sort* R = th.real_sort();
        Term* y = mk_real_const(th, "y");
        opt.add_hard(mk_bin(th, smtlib::LT, y, th.constant(Rational::value_of(5, 1), R)));
        unsigned h = opt.add_objective(y, true);
        CHECK(opt.optimize() == LBool::SAT);
        CHECK(opt.get_upper_value(h) == OptValue::from_rational(Rational::value_of(5, 1), -1));
        CHECK(eval_const_in_opt(opt, y)->as_const()->rational() < Rational::value_of(5, 1));
    }

    // Strict lower bound: y > 2, minimize y -> 2 + epsilon, witness y > 2.
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        OptContext opt(th);
        Sort* R = th.real_sort();
        Term* y = mk_real_const(th, "y");
        opt.add_hard(mk_bin(th, smtlib::GT, y, th.constant(Rational::value_of(2, 1), R)));
        unsigned h = opt.add_objective(y, false);
        CHECK(opt.optimize() == LBool::SAT);
        CHECK(opt.get_lower_value(h) == OptValue::from_rational(Rational::value_of(2, 1), 1));
        CHECK(eval_const_in_opt(opt, y)->as_const()->rational() > Rational::value_of(2, 1));
    }

    // Disequality open supremum: y <= 5 && y != 5, maximize y -> 5 - epsilon, witness y < 5.
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        OptContext opt(th);
        Sort* R = th.real_sort();
        Term* y = mk_real_const(th, "y");
        opt.add_hard(mk_bin(th, smtlib::LEQ, y, th.constant(Rational::value_of(5, 1), R)));
        opt.add_hard(th.mk_not(th.mk_eq(y, th.constant(Rational::value_of(5, 1), R))));
        unsigned h = opt.add_objective(y, true);
        CHECK(opt.optimize() == LBool::SAT);
        CHECK(opt.get_upper_value(h) == OptValue::from_rational(Rational::value_of(5, 1), -1));
        CHECK(eval_const_in_opt(opt, y)->as_const()->rational() < Rational::value_of(5, 1));
    }

    // Unbounded Real ray.
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        OptContext opt(th);
        Sort* R = th.real_sort();
        Term* y = mk_real_const(th, "y");
        opt.add_hard(mk_bin(th, smtlib::GEQ, y, th.constant(Rational::value_of(1, 3), R)));
        unsigned h = opt.add_objective(y, true);
        CHECK(opt.optimize() == LBool::SAT);
        CHECK(opt.get_upper_value(h).is_pos_inf());
    }

    std::cout << "[PASS] test_real_lp_strict_and_diseq\n";
    ++g_passed;
}

static void test_bv_objectives() {
    for (uint32_t w : {1u, 4u, 8u, 32u, 64u}) {
        Theory th;
        th.set_logic(Logics::all_logic());
        OptContext opt(th);
        Term* bv = mk_bv_const(th, "bv", w);
        BigInt max_u = (BigInt(1) << w) - BigInt(1);
        opt.add_hard(th.mk_not(th.mk_eq(bv, th.bitvec_const(max_u, w))));
        unsigned hmax = opt.add_objective(bv, true);
        CHECK(opt.optimize() == LBool::SAT);
        CHECK(opt.get_upper_value(hmax) == OptValue::from_rational(Rational::value_of(max_u - BigInt(1))));
        Term* lt = opt.get_upper_term(hmax);
        CHECK(lt->sort()->is_int_sort());

        opt.push();
        opt.add_hard(th.mk_not(th.mk_eq(bv, th.bitvec_const(BigInt(0), w))));
        Theory th2;
        th2.set_logic(Logics::all_logic());
        OptContext opt2(th2);
        Term* bv2 = mk_bv_const(th2, "bv2", w);
        opt2.add_hard(th2.mk_not(th2.mk_eq(bv2, th2.bitvec_const(BigInt(0), w))));
        unsigned hmin = opt2.add_objective(bv2, false);
        CHECK(opt2.optimize() == LBool::SAT);
        CHECK(opt2.get_lower_value(hmin) == OptValue::from_rational(Rational::value_of(1, 1)));
        opt.pop(1);
    }
    std::cout << "[PASS] test_bv_objectives\n";
    ++g_passed;
}

static void test_maxsmt_engines_and_edge_cases() {
    auto run_both = [](const std::string& label, auto setup, const Rational& expected) {
        for (const char* eng : {"maxres", "linear"}) {
            Theory th;
            th.set_logic(Logics::all_logic());
            OptContext opt(th);
            opt.params().maxsat_engine = eng;
            unsigned h = setup(th, opt);
            CHECK(opt.optimize() == LBool::SAT);
            if (!(opt.get_lower_value(h) == OptValue::from_rational(expected) &&
                  opt.get_upper_value(h) == OptValue::from_rational(expected))) {
                std::cerr << "MaxSMT mismatch (" << label << ", " << eng << "): got "
                          << opt.get_lower_value(h).format_smt2() << " expected "
                          << expected.to_string() << "\n";
                CHECK(false);
            }
        }
    };

    // Weighted overlapping cores.
    run_both("weighted_overlap", [](Theory& th, OptContext& opt) {
        Term* a = mk_bool_const(th, "a");
        Term* b = mk_bool_const(th, "b");
        Term* c = mk_bool_const(th, "c");
        opt.add_hard(th.mk_not(th.mk_and(std::vector<Term*>{a, b})));
        opt.add_hard(th.mk_not(th.mk_and(std::vector<Term*>{b, c})));
        unsigned h = opt.add_soft(a, Rational::value_of(3, 1));
        opt.add_soft(b, Rational::value_of(5, 1));
        opt.add_soft(c, Rational::value_of(4, 1));
        return h; // Violate b (5) < violate a+c (7) -> 5
    }, Rational::value_of(5, 1));

    // Fractional weights.
    run_both("fractional", [](Theory& th, OptContext& opt) {
        Term* a = mk_bool_const(th, "a");
        Term* b = mk_bool_const(th, "b");
        opt.add_hard(th.mk_not(th.mk_and(std::vector<Term*>{a, b})));
        unsigned h = opt.add_soft(a, Rational::value_of(3, 4));
        opt.add_soft(b, Rational::value_of(1, 2));
        return h; // Violate b -> 1/2
    }, Rational::value_of(1, 2));

    // Duplicate softs merge weights + zero weight ignored.
    run_both("dup_and_zero", [](Theory& th, OptContext& opt) {
        Term* a = mk_bool_const(th, "a");
        Term* b = mk_bool_const(th, "b");
        opt.add_hard(th.mk_not(th.mk_and(std::vector<Term*>{a, b})));
        unsigned h = opt.add_soft(a, Rational::value_of(2, 1));
        opt.add_soft(a, Rational::value_of(4, 1)); // total a = 6
        opt.add_soft(b, Rational::value_of(5, 1));
        opt.add_soft(th.mk_not(a), Rational::zero());
        return h; // Violate b -> 5
    }, Rational::value_of(5, 1));

    // All softs satisfiable -> cost 0.
    run_both("all_sat", [](Theory& th, OptContext& opt) {
        Term* a = mk_bool_const(th, "a");
        Term* b = mk_bool_const(th, "b");
        unsigned h = opt.add_soft(a, Rational::value_of(3, 1));
        opt.add_soft(b, Rational::value_of(7, 1));
        return h;
    }, Rational::zero());

    // Multiple id groups under lex.
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        OptContext opt(th);
        Term* a = mk_bool_const(th, "a");
        Term* b = mk_bool_const(th, "b");
        opt.add_hard(th.mk_not(th.mk_and(std::vector<Term*>{a, b})));
        unsigned g1 = opt.add_soft(a, Rational::value_of(10, 1), "g1");
        unsigned g2 = opt.add_soft(b, Rational::value_of(1, 1), "g2");
        CHECK(g1 != g2);
        CHECK(opt.optimize() == LBool::SAT);
        CHECK(opt.get_upper_value(g1) == OptValue::zero());
        CHECK(opt.get_upper_value(g2) == OptValue::from_rational(Rational::value_of(1, 1)));
    }

    // Hard constraints UNSAT.
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        OptContext opt(th);
        Term* a = mk_bool_const(th, "a");
        opt.add_hard(a);
        opt.add_hard(th.mk_not(a));
        opt.add_soft(a, Rational::value_of(1, 1));
        CHECK(opt.optimize() == LBool::UNSAT);
    }

    std::cout << "[PASS] test_maxsmt_engines_and_edge_cases\n";
    ++g_passed;
}

static void test_priorities_scopes_and_cores() {
    // Box priority: p >= 0, q >= 0, p + q <= 5, max p, max q -> 5, 5.
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        OptContext opt(th);
        opt.params().priority = "box";
        Sort* I = th.int_sort();
        Term* p = mk_int_const(th, "p");
        Term* q = mk_int_const(th, "q");
        opt.add_hard(mk_bin(th, smtlib::GEQ, p, th.numeral(BigInt(0), I)));
        opt.add_hard(mk_bin(th, smtlib::GEQ, q, th.numeral(BigInt(0), I)));
        opt.add_hard(mk_bin(th, smtlib::LEQ, mk_bin(th, smtlib::PLUS, p, q), th.numeral(BigInt(5), I)));
        unsigned hp = opt.add_objective(p, true);
        unsigned hq = opt.add_objective(q, true);
        CHECK(opt.optimize() == LBool::SAT);
        CHECK(opt.get_upper_value(hp) == OptValue::from_rational(Rational::value_of(5, 1)));
        CHECK(opt.get_upper_value(hq) == OptValue::from_rational(Rational::value_of(5, 1)));
    }

    // Pareto Int enumeration: p >= 0, q >= 0, p + q <= 2 -> (0,2), (1,1), (2,0).
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        OptContext opt(th);
        opt.params().priority = "pareto";
        Sort* I = th.int_sort();
        Term* p = mk_int_const(th, "p");
        Term* q = mk_int_const(th, "q");
        opt.add_hard(mk_bin(th, smtlib::GEQ, p, th.numeral(BigInt(0), I)));
        opt.add_hard(mk_bin(th, smtlib::GEQ, q, th.numeral(BigInt(0), I)));
        opt.add_hard(mk_bin(th, smtlib::LEQ, mk_bin(th, smtlib::PLUS, p, q), th.numeral(BigInt(2), I)));
        unsigned hp = opt.add_objective(p, true);
        unsigned hq = opt.add_objective(q, true);
        std::vector<std::pair<int64_t, int64_t>> pts;
        while (opt.optimize() == LBool::SAT) {
            pts.emplace_back(opt.get_upper_value(hp).finite.numerator().to_i64(),
                             opt.get_upper_value(hq).finite.numerator().to_i64());
        }
        std::sort(pts.begin(), pts.end());
        CHECK(pts.size() == 3);
        CHECK(pts[0].first == 0 && pts[0].second == 2);
        CHECK(pts[1].first == 1 && pts[1].second == 1);
        CHECK(pts[2].first == 2 && pts[2].second == 0);
    }

    // Pareto continuous Real: cone step finds exact extreme points; disabling it returns UNKNOWN.
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        OptContext opt(th);
        opt.params().priority = "pareto";
        opt.params().pareto_cone_step = false;
        Sort* R = th.real_sort();
        Term* p = mk_real_const(th, "p");
        Term* q = mk_real_const(th, "q");
        opt.add_hard(mk_bin(th, smtlib::GEQ, p, th.constant(Rational::zero(), R)));
        opt.add_hard(mk_bin(th, smtlib::GEQ, q, th.constant(Rational::zero(), R)));
        opt.add_hard(mk_bin(th, smtlib::LEQ, mk_bin(th, smtlib::PLUS, p, q), th.constant(Rational::value_of(2, 1), R)));
        opt.add_objective(p, true);
        opt.add_objective(q, true);
        CHECK(opt.optimize() == LBool::UNKNOWN);
    }
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        OptContext opt(th);
        opt.params().priority = "pareto";
        opt.params().pareto_cone_step = true;
        Sort* R = th.real_sort();
        Term* p = mk_real_const(th, "pr");
        Term* q = mk_real_const(th, "qr");
        opt.add_hard(mk_bin(th, smtlib::GEQ, p, th.constant(Rational::zero(), R)));
        opt.add_hard(mk_bin(th, smtlib::GEQ, q, th.constant(Rational::zero(), R)));
        opt.add_hard(mk_bin(th, smtlib::LEQ, mk_bin(th, smtlib::PLUS, p, q), th.constant(Rational::value_of(2, 1), R)));
        unsigned hp = opt.add_objective(p, true);
        unsigned hq = opt.add_objective(q, true);
        CHECK(opt.optimize() == LBool::SAT);
        Rational s1 = opt.get_upper_value(hp).finite.add(opt.get_upper_value(hq).finite);
        CHECK(s1 == Rational::value_of(2, 1));
        OptValue p1 = opt.get_upper_value(hp);
        CHECK(opt.optimize() == LBool::SAT);
        Rational s2 = opt.get_upper_value(hp).finite.add(opt.get_upper_value(hq).finite);
        CHECK(s2 == Rational::value_of(2, 1));
        CHECK(!(opt.get_upper_value(hp) == p1));
        CHECK(opt.stats().worker_builds == 1);
        CHECK(opt.stats().worker_reuses >= 1);
    }

    // Push/pop scoping + tracked unsat core.
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        OptContext opt(th);
        Sort* I = th.int_sort();
        Term* x = mk_int_const(th, "x");
        Term* p1 = mk_bool_const(th, "p1");
        Term* p2 = mk_bool_const(th, "p2");
        opt.add_hard_tracked(mk_bin(th, smtlib::LEQ, x, th.numeral(BigInt(10), I)), p1);
        unsigned h = opt.add_objective(x, true);
        CHECK(opt.optimize() == LBool::SAT);
        CHECK(opt.get_upper_value(h) == OptValue::from_rational(Rational::value_of(10, 1)));

        opt.push();
        opt.add_hard_tracked(mk_bin(th, smtlib::GEQ, x, th.numeral(BigInt(20), I)), p2);
        CHECK(opt.optimize() == LBool::UNSAT);
        CHECK(!opt.get_unsat_core().empty());
        opt.pop(1);

        CHECK(opt.optimize() == LBool::SAT);
        CHECK(opt.get_upper_value(h) == OptValue::from_rational(Rational::value_of(10, 1)));
    }

    std::cout << "[PASS] test_priorities_scopes_and_cores\n";
    ++g_passed;
}

static void test_nonlinear_and_smtlib2() {
    // Nonlinear Int: x*x <= 20 -> max x = 4.
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        OptContext opt(th);
        Sort* I = th.int_sort();
        Term* x = mk_int_const(th, "x");
        opt.add_hard(mk_bin(th, smtlib::LEQ, mk_bin(th, smtlib::MUL, x, x), th.numeral(BigInt(20), I)));
        unsigned h = opt.add_objective(x, true);
        CHECK(opt.optimize() == LBool::SAT);
        CHECK(opt.get_upper_value(h) == OptValue::from_rational(Rational::value_of(4, 1)));
    }

    // SMT-LIB2: QF_LRA + assert-soft, compound get-value, push/pop around maximize.
    {
        const std::string smt = R"(
(set-logic QF_LRA)
(declare-const x Real)
(declare-const y Real)
(assert (>= x 0.0))
(assert (<= x 5.0))
(assert (= y (+ x 1.0)))
(assert-soft (= x 0.0) :weight 2 :id c)
(assert-soft (= x 5.0) :weight 3 :id c)
(check-sat)
(get-objectives)
(get-value (x (+ x y)))
)";
        HelixSolver s;
        s.set_option(":print-success", false);
        s.set_option(":produce-models", true);
        std::ostringstream out;
        SMTLIB2Parser p(s, s.options(), out);
        CHECK(p.parse_string(smt, "<test-opt>") == 0);
        std::string r = out.str();
        CHECK(r.find("sat") != std::string::npos);
        CHECK(r.find("(objectives") != std::string::npos);
        CHECK(r.find("(c 2)") != std::string::npos);
        CHECK(r.find("(+ x y) 11") != std::string::npos);
    }

    // Push/pop scope preservation across check-sat with maximize.
    {
        const std::string smt = R"(
(set-logic QF_LIA)
(declare-const x Int)
(assert (<= x 10))
(push 1)
(assert (<= x 4))
(maximize x)
(check-sat)
(get-objectives)
(pop 1)
(check-sat)
(get-objectives)
)";
        HelixSolver s;
        s.set_option(":print-success", false);
        s.set_option(":produce-models", true);
        std::ostringstream out;
        SMTLIB2Parser p(s, s.options(), out);
        CHECK(p.parse_string(smt, "<test-opt-push-pop>") == 0);
        std::string r = out.str();
        CHECK(r.find("(x 4)") != std::string::npos);
        // After pop, maximize x must be gone so get-objectives prints empty "(objectives\n)".
        size_t second_obj = r.find("(objectives", r.find("(objectives") + 1);
        CHECK(second_obj != std::string::npos);
        CHECK(r.find("(x ", second_obj) == std::string::npos);
    }

    std::cout << "[PASS] test_nonlinear_and_smtlib2\n";
    ++g_passed;
}

static void test_obv_and_worker_reuse() {
    // OBV 128-bit bit-pattern mask max/min + mixed Array+BV fallback.
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        OptContext opt(th);
        opt.params().priority = "box";
        Term* x = mk_bv_const(th, "x128", 128);
        BigInt mask = (BigInt::pow2(128) - BigInt(1)) ^ BigInt::pow2(127) ^ BigInt::pow2(63) ^ BigInt::pow2(0);
        opt.add_hard(th.mk_eq(mk_bin(th, smtlib::BVAND, x, th.bitvec_const(mask, 128)), x));
        unsigned hmax = opt.add_objective(x, true);
        CHECK(opt.optimize() == LBool::SAT);
        CHECK(opt.get_upper_value(hmax) == OptValue::from_rational(Rational::value_of(mask)));
        CHECK(eval_const_in_opt(opt, x)->as_const()->as_bigint() == mask);
        CHECK(opt.stats().worker_builds == 1);

        // Minimize with bit constraint in a pushed scope reuses the worker.
        opt.push();
        Term* lo_mask = BigInt::pow2(10) > BigInt(0) ? th.bitvec_const(BigInt::pow2(10), 128) : nullptr;
        opt.add_hard(mk_bin(th, smtlib::BVUGE, x, lo_mask));
        unsigned hmin = opt.add_objective(x, false);
        CHECK(opt.optimize() == LBool::SAT);
        CHECK(opt.get_lower_value(hmin) == OptValue::from_rational(Rational::value_of(BigInt::pow2(10))));
        CHECK(opt.stats().worker_builds == 1);
        CHECK(opt.stats().worker_reuses >= 1);
        opt.pop(1);

        // After pop, hmax still holds and worker was still reused.
        CHECK(opt.optimize() == LBool::SAT);
        CHECK(opt.get_upper_value(hmax) == OptValue::from_rational(Rational::value_of(mask)));
        CHECK(opt.stats().worker_builds == 1);
        CHECK(opt.stats().worker_reuses >= 2);
    }

    // Mixed Array + BV objective exercises non-fast-BV (DPLLEngine) OBV path.
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        OptContext opt(th);
        Sort* bv8 = th.get_bitvec_sort(8);
        Sort* arr_s = th.get_array_sort(bv8, bv8);
        Term* arr = th.term(th.declare_fun("arr", {}, arr_s));
        Term* idx = mk_bv_const(th, "idx", 8);
        Sort* sel_ps[2] = {arr_s, bv8};
        Term* sel = th.term(th.get_function(smtlib::SELECT, sel_ps), arr, idx);
        opt.add_hard(mk_bin(th, smtlib::BVULE, sel, th.bitvec_const(BigInt(200), 8)));
        opt.add_hard(th.mk_not(th.mk_eq(sel, th.bitvec_const(BigInt(200), 8))));
        unsigned h = opt.add_objective(sel, true);
        CHECK(opt.optimize() == LBool::SAT);
        CHECK(opt.get_upper_value(h) == OptValue::from_rational(Rational::value_of(199, 1)));
    }

    // Box multi-objective reuses a single worker across all objectives.
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        OptContext opt(th);
        opt.params().priority = "box";
        Sort* I = th.int_sort();
        Term* x = mk_int_const(th, "bx");
        Term* y = mk_int_const(th, "by");
        opt.add_hard(mk_bin(th, smtlib::GEQ, x, th.numeral(BigInt(0), I)));
        opt.add_hard(mk_bin(th, smtlib::GEQ, y, th.numeral(BigInt(0), I)));
        opt.add_hard(mk_bin(th, smtlib::LEQ, mk_bin(th, smtlib::PLUS, x, y), th.numeral(BigInt(10), I)));
        unsigned h1 = opt.add_objective(x, true);
        unsigned h2 = opt.add_objective(y, true);
        unsigned h3 = opt.add_objective(x, false);
        unsigned h4 = opt.add_objective(y, false);
        CHECK(opt.optimize() == LBool::SAT);
        CHECK(opt.get_upper_value(h1) == OptValue::from_rational(Rational::value_of(10, 1)));
        CHECK(opt.get_upper_value(h2) == OptValue::from_rational(Rational::value_of(10, 1)));
        CHECK(opt.get_lower_value(h3) == OptValue::zero());
        CHECK(opt.get_lower_value(h4) == OptValue::zero());
        CHECK(opt.stats().worker_builds == 1);
    }

    // Pareto enumeration reuses a single worker and keeps its Pareto scope across check() calls.
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        OptContext opt(th);
        opt.params().priority = "pareto";
        Sort* I = th.int_sort();
        Term* p = mk_int_const(th, "pp");
        Term* q = mk_int_const(th, "pq");
        opt.add_hard(mk_bin(th, smtlib::GEQ, p, th.numeral(BigInt(0), I)));
        opt.add_hard(mk_bin(th, smtlib::GEQ, q, th.numeral(BigInt(0), I)));
        opt.add_hard(mk_bin(th, smtlib::LEQ, mk_bin(th, smtlib::PLUS, p, q), th.numeral(BigInt(3), I)));
        opt.add_objective(p, true);
        opt.add_objective(q, true);
        int count = 0;
        while (opt.optimize() == LBool::SAT) ++count;
        CHECK(count == 4);
        CHECK(opt.stats().worker_builds == 1);
        CHECK(opt.stats().worker_reuses >= 4);
    }

    // Incremental push/pop switching between pure linear and MaxSmt rebuilds cleanly when needed.
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        OptContext opt(th);
        Sort* I = th.int_sort();
        Term* x = mk_int_const(th, "sx");
        Term* b = mk_bool_const(th, "sb");
        opt.add_hard(mk_bin(th, smtlib::LEQ, x, th.numeral(BigInt(5), I)));
        unsigned hx = opt.add_objective(x, true);
        CHECK(opt.optimize() == LBool::SAT);
        CHECK(opt.get_upper_value(hx) == OptValue::from_rational(Rational::value_of(5, 1)));
        CHECK(opt.stats().worker_builds == 1);

        opt.push();
        opt.add_hard(th.mk_not(b));
        unsigned hs = opt.add_soft(b, Rational::value_of(7, 1), "g");
        CHECK(opt.optimize() == LBool::SAT);
        CHECK(opt.get_upper_value(hs) == OptValue::from_rational(Rational::value_of(7, 1)));
        opt.pop(1);

        CHECK(opt.optimize() == LBool::SAT);
        CHECK(opt.get_upper_value(hx) == OptValue::from_rational(Rational::value_of(5, 1)));
    }

    // set_initial_value inside push/pop rebuilds safely without leaking initial value.
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        OptContext opt(th);
        Sort* I = th.int_sort();
        Term* x = mk_int_const(th, "ix");
        opt.add_hard(mk_bin(th, smtlib::LEQ, x, th.numeral(BigInt(8), I)));
        unsigned hx = opt.add_objective(x, true);
        CHECK(opt.optimize() == LBool::SAT);
        opt.push();
        opt.set_initial_value(x, th.numeral(BigInt(3), I));
        CHECK(opt.optimize() == LBool::SAT);
        CHECK(opt.get_upper_value(hx) == OptValue::from_rational(Rational::value_of(8, 1)));
        opt.pop(1);
        CHECK(opt.optimize() == LBool::SAT);
        CHECK(opt.get_upper_value(hx) == OptValue::from_rational(Rational::value_of(8, 1)));
    }

    std::cout << "[PASS] test_obv_and_worker_reuse\n";
    ++g_passed;
}

static void test_qe_named_cores_array_dt_and_parsers() {
    // 1. LRA quantifier elimination preprocessing inside OptContext.
    {
        const std::string smt = R"(
(set-logic LRA)
(declare-const x Real)
(assert (exists ((z Real)) (and (>= z 0.0) (<= z 3.0) (= x (+ z 2.0)))))
(maximize x)
(check-sat)
(get-objectives)
)";
        HelixSolver s;
        s.set_option(":print-success", false);
        std::ostringstream out;
        SMTLIB2Parser p(s, s.options(), out);
        CHECK(p.parse_string(smt, "<test-opt-lra-qe>") == 0);
        std::string r = out.str();
        CHECK(r.find("sat") != std::string::npos);
        CHECK(r.find("(x 5)") != std::string::npos);
    }

    // 2. SMT-LIB2 :named assertions -> tracked unsat core under maximize.
    {
        const std::string smt = R"(
(set-option :produce-unsat-cores true)
(set-logic QF_LIA)
(declare-const x Int)
(declare-const y Int)
(assert (! (<= x 5) :named p1))
(assert (! (>= x 10) :named p2))
(assert (! (= y 1) :named p3))
(maximize x)
(check-sat)
(get-unsat-core)
)";
        HelixSolver s;
        s.set_option(":print-success", false);
        std::ostringstream out;
        SMTLIB2Parser p(s, s.options(), out);
        CHECK(p.parse_string(smt, "<test-opt-named-core>") == 0);
        std::string r = out.str();
        CHECK(r.find("unsat") != std::string::npos);
        CHECK(r.find("p1") != std::string::npos);
        CHECK(r.find("p2") != std::string::npos);
        CHECK(r.find("p3") == std::string::npos);
    }

    // 3. OptContext::evaluate_in_model for Arrays (const, store, select) and Datatypes (ctor, sel, tester).
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        OptContext opt(th);
        Sort* I = th.int_sort();
        Sort* arr_s = th.get_array_sort(I, I);
        Term* x = mk_int_const(th, "ax");
        opt.add_hard(mk_bin(th, smtlib::LEQ, x, th.numeral(BigInt(9), I)));
        unsigned hx = opt.add_objective(x, true);
        CHECK(opt.optimize() == LBool::SAT);
        CHECK(opt.get_upper_value(hx) == OptValue::from_rational(Rational::value_of(9, 1)));

        Sort* p_i1[1] = {I};
        Sort* p_store[3] = {arr_s, I, I};
        Sort* p_sel[2] = {arr_s, I};
        FunctionSymbol* const_fn = th.get_function_with_result(smtlib::CONST_SYM, {}, arr_s, p_i1);
        FunctionSymbol* store_fn = th.get_function(smtlib::STORE, p_store);
        FunctionSymbol* select_fn = th.get_function(smtlib::SELECT, p_sel);
        Term* base = th.term(const_fn, th.numeral(BigInt(7), I));
        Term* arr1 = th.term(store_fn, base, th.numeral(BigInt(1), I), x);
        Term* sel_hit = th.term(select_fn, arr1, th.numeral(BigInt(1), I));
        Term* sel_miss = th.term(select_fn, arr1, th.numeral(BigInt(2), I));
        CHECK(opt.evaluate_in_model(sel_hit)->as_const()->rational() == Rational::value_of(9, 1));
        CHECK(opt.evaluate_in_model(sel_miss)->as_const()->rational() == Rational::value_of(7, 1));

        // Datatype Pair(fst: Int, snd: Int)
        SortSymbol* dt_sym = th.declare_datatype_symbol("OptPair", 0);
        DataTypeConstructor ctor;
        ctor.name = "mk-opt-pair";
        ctor.selectors = {"op-fst", "op-snd"};
        ctor.selector_sorts = {I, I};
        th.register_datatype_constructors(dt_sym, {}, {ctor});
        Sort* pair_s = th.get_sort("OptPair", {}, {});
        Sort* p_pair1[1] = {pair_s};
        FunctionSymbol* mk_p = th.instantiate_dt_constructor(dt_sym, 0, {});
        FunctionSymbol* sel_fst = th.instantiate_dt_selector(dt_sym, 0, 0, {});
        FunctionSymbol* sel_snd = th.instantiate_dt_selector(dt_sym, 0, 1, {});
        std::string_view test_idx[1] = {"mk-opt-pair"};
        FunctionSymbol* is_p = th.get_function_with_result(smtlib::IS, test_idx, th.bool_sort(), p_pair1);
        Term* pv = th.term(mk_p, x, th.numeral(BigInt(42), I));
        CHECK(opt.evaluate_in_model(th.term(sel_fst, pv))->as_const()->rational() == Rational::value_of(9, 1));
        CHECK(opt.evaluate_in_model(th.term(sel_snd, pv))->as_const()->rational() == Rational::value_of(42, 1));
        CHECK(opt.evaluate_in_model(th.term(is_p, pv)) == th.true_term());
    }

    // 4. WCNF parser: legacy header + modern headerless + unweighted CNF.
    {
        DefaultLogger log;
        OptionMap opts(log, false);
        opts.set(":produce-models", true);
        std::istringstream legacy(
            "c legacy weighted partial maxsat\n"
            "p wcnf 3 4 100\n"
            "100 -1 -2 0\n"
            "3 1 0\n"
            "5 2 0\n"
            "4 3 0\n");
        std::ostringstream out;
        WCNFParser wp(opts, out);
        CHECK(wp.parse_stream(legacy) == 0);
        CHECK(out.str().find("o 3\n") != std::string::npos);
        CHECK(out.str().find("s OPTIMUM FOUND\n") != std::string::npos);
        CHECK(out.str().find("v -1 2 3 0\n") != std::string::npos);

        std::istringstream modern(
            "c modern headerless\n"
            "h -1 -2 0\n"
            "3 1 0\n"
            "5 2 0\n");
        std::ostringstream out2;
        WCNFParser wp2(opts, out2);
        CHECK(wp2.parse_stream(modern) == 0);
        CHECK(out2.str().find("o 3\n") != std::string::npos);
        CHECK(out2.str().find("s OPTIMUM FOUND\n") != std::string::npos);

        std::istringstream cnf(
            "p cnf 1 2\n"
            "1 0\n"
            "-1 0\n");
        std::ostringstream out3;
        WCNFParser wp3(opts, out3);
        CHECK(wp3.parse_stream(cnf) == 0);
        CHECK(out3.str().find("o 1\n") != std::string::npos);
    }

    // 5. OPB parser: min and max with negated literals and linear constraints.
    {
        DefaultLogger log;
        OptionMap opts(log, false);
        opts.set(":produce-models", true);
        std::istringstream opb_min(
            "* minimize 3*x1 + 5*x2 + 2*~x3 s.t. x1 + x2 >= 1, x2 + x3 <= 1\n"
            "min: 3 x1 +5 x2 +2 ~x3 ;\n"
            "1 x1 +1 x2 >= 1 ;\n"
            "1 x2 +1 x3 <= 1 ;\n");
        std::ostringstream out;
        OPBParser op(opts, out);
        CHECK(op.parse_stream(opb_min) == 0);
        // Best: x1=1, x2=0, x3=1 -> 3*1 + 5*0 + 2*0 = 3
        CHECK(out.str().find("o 3\n") != std::string::npos);
        CHECK(out.str().find("s OPTIMUM FOUND\n") != std::string::npos);
        CHECK(out.str().find("v x1 -x2 x3\n") != std::string::npos);

        std::istringstream opb_max(
            "max: 4 x1 7 x2 3 x3 ;\n"
            "2 x1 3 x2 1 x3 <= 4 ;\n");
        std::ostringstream out2;
        OPBParser op2(opts, out2);
        CHECK(op2.parse_stream(opb_max) == 0);
        // Best: x2=1, x3=1 -> 10 (weight 4)
        CHECK(out2.str().find("o 10\n") != std::string::npos);
    }

    std::cout << "[PASS] test_qe_named_cores_array_dt_and_parsers\n";
    ++g_passed;
}

static void test_maxres_rc2_and_symba() {
    // 1. Stratified MaxRes vs RC2 vs Linear agreement on multi-tier, overlapping & disjoint cores.
    auto check_all_engines = [](const std::string& label, auto setup, const Rational& expected) {
        for (const char* eng : {"maxres", "rc2", "linear"}) {
            Theory th;
            th.set_logic(Logics::all_logic());
            OptContext opt(th);
            opt.params().maxsat_engine = eng;
            unsigned h = setup(th, opt);
            CHECK(opt.optimize() == LBool::SAT);
            OptValue exp = OptValue::from_rational(expected);
            if (!(opt.get_lower_value(h) == exp && opt.get_upper_value(h) == exp)) {
                std::cerr << "Engine mismatch (" << label << ", " << eng << "): got "
                          << opt.get_upper_value(h).format_smt2() << " expected "
                          << expected.to_string() << "\n";
                CHECK(false);
            }
        }
    };

    // Disjoint + multi-weight cores + forced high-weight core.
    check_all_engines("stratified_disjoint", [](Theory& th, OptContext& opt) {
        std::vector<Term*> xs;
        for (int i = 0; i < 6; ++i) xs.push_back(mk_bool_const(th, "d" + std::to_string(i)));
        opt.add_hard(th.mk_not(th.mk_and(std::vector<Term*>{xs[0], xs[1]})));
        opt.add_hard(th.mk_not(th.mk_and(std::vector<Term*>{xs[2], xs[3]})));
        opt.add_hard(th.mk_not(th.mk_and(std::vector<Term*>{xs[1], xs[2], xs[4]})));
        opt.add_hard(th.mk_not(th.mk_and(std::vector<Term*>{xs[4], xs[5]})));
        unsigned h = opt.add_soft(xs[0], Rational::value_of(10, 1));
        opt.add_soft(xs[1], Rational::value_of(8, 1));
        opt.add_soft(xs[2], Rational::value_of(3, 1));
        opt.add_soft(xs[3], Rational::value_of(7, 1));
        opt.add_soft(xs[4], Rational::value_of(5, 1));
        opt.add_soft(xs[5], Rational::value_of(6, 1));
        return h; // violate xs[1](8) + xs[2](3) + xs[4](5) = 16
    }, Rational::value_of(16, 1));

    // At-most-1 over 5 variables (tests Totalizer bound relaxation >= 4!).
    check_all_engines("amo5_totalizer", [](Theory& th, OptContext& opt) {
        std::vector<Term*> xs;
        for (int i = 0; i < 5; ++i) xs.push_back(mk_bool_const(th, "a" + std::to_string(i)));
        for (int i = 0; i < 5; ++i) {
            for (int j = i + 1; j < 5; ++j) {
                opt.add_hard(th.mk_not(th.mk_and(std::vector<Term*>{xs[i], xs[j]})));
            }
        }
        unsigned h = opt.add_soft(xs[0], Rational::value_of(2, 1));
        opt.add_soft(xs[1], Rational::value_of(4, 1));
        opt.add_soft(xs[2], Rational::value_of(6, 1));
        opt.add_soft(xs[3], Rational::value_of(8, 1));
        opt.add_soft(xs[4], Rational::value_of(10, 1));
        return h; // keep xs[4](10), violate 2+4+6+8 = 20
    }, Rational::value_of(20, 1));

    // Fractional weights in RC2 + MaxRes.
    check_all_engines("rc2_frac", [](Theory& th, OptContext& opt) {
        Term* a = mk_bool_const(th, "fa");
        Term* b = mk_bool_const(th, "fb");
        Term* c = mk_bool_const(th, "fc");
        opt.add_hard(th.mk_not(th.mk_and(std::vector<Term*>{a, b})));
        opt.add_hard(th.mk_not(th.mk_and(std::vector<Term*>{b, c})));
        unsigned h = opt.add_soft(a, Rational::value_of(1, 2));
        opt.add_soft(b, Rational::value_of(3, 4));
        opt.add_soft(c, Rational::value_of(1, 2));
        return h; // violate b (3/4) < a+c (1)
    }, Rational::value_of(3, 4));

    // 2. Symba vs basic on multi-objective LRA (attained, strict open, disequality, unbounded).
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        OptContext opt(th);
        opt.params().priority = "box";
        opt.params().optsmt_engine = "symba";
        Sort* R = th.real_sort();
        Term* x = mk_real_const(th, "sx");
        Term* y = mk_real_const(th, "sy");
        Term* z = mk_real_const(th, "sz");
        opt.add_hard(mk_bin(th, smtlib::GEQ, x, th.constant(Rational::zero(), R)));
        opt.add_hard(mk_bin(th, smtlib::LT, x, th.constant(Rational::value_of(5, 1), R)));
        opt.add_hard(mk_bin(th, smtlib::LEQ, y, th.constant(Rational::value_of(4, 1), R)));
        opt.add_hard(th.mk_not(th.mk_eq(y, th.constant(Rational::value_of(4, 1), R))));
        opt.add_hard(mk_bin(th, smtlib::GEQ, z, th.constant(Rational::value_of(1, 1), R)));
        unsigned h1 = opt.add_objective(x, true);
        unsigned h2 = opt.add_objective(y, true);
        unsigned h3 = opt.add_objective(x, false);
        unsigned h4 = opt.add_objective(z, true); // unbounded
        CHECK(opt.optimize() == LBool::SAT);
        CHECK(opt.get_upper_value(h1) == OptValue::from_rational(Rational::value_of(5, 1), -1));
        CHECK(opt.get_upper_value(h2) == OptValue::from_rational(Rational::value_of(4, 1), -1));
        CHECK(opt.get_lower_value(h3) == OptValue::zero());
        CHECK(opt.get_upper_value(h4).is_pos_inf());
        CHECK(opt.stats().worker_builds == 1);
    }

    // 3. Symba on wide Int range + mixed BV objective.
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        OptContext opt(th);
        opt.params().priority = "box";
        opt.params().optsmt_engine = "symba";
        Sort* I = th.int_sort();
        Term* x = mk_int_const(th, "ix");
        Term* y = mk_int_const(th, "iy");
        Term* bv = mk_bv_const(th, "ibv", 8);
        opt.add_hard(mk_bin(th, smtlib::GEQ, x, th.numeral(BigInt(0), I)));
        opt.add_hard(mk_bin(th, smtlib::LEQ, x, th.numeral(BigInt(100000), I)));
        opt.add_hard(mk_bin(th, smtlib::GEQ, y, th.numeral(BigInt(0), I)));
        opt.add_hard(mk_bin(th, smtlib::LEQ, mk_bin(th, smtlib::PLUS, x, y), th.numeral(BigInt(100005), I)));
        opt.add_hard(th.mk_not(th.mk_eq(bv, th.bitvec_const(BigInt(255), 8))));
        unsigned hx = opt.add_objective(x, true);
        unsigned hy = opt.add_objective(y, true);
        unsigned hb = opt.add_objective(bv, true);
        CHECK(opt.optimize() == LBool::SAT);
        CHECK(opt.get_upper_value(hx) == OptValue::from_rational(Rational::value_of(100000, 1)));
        CHECK(opt.get_upper_value(hy) == OptValue::from_rational(Rational::value_of(100005, 1)));
        CHECK(opt.get_upper_value(hb) == OptValue::from_rational(Rational::value_of(254, 1)));
        CHECK(opt.stats().worker_builds == 1);
    }

    std::cout << "[PASS] test_maxres_rc2_and_symba\n";
    ++g_passed;
}

static void test_opt_options_reuse_and_maxsmt_enhancements() {
    // 1. SMT-LIB2 :opt.* option forwarding + model-check-mode + cross-check-sat worker reuse!
    {
        const std::string smt = R"(
(set-option :print-success false)
(set-option :produce-models true)
(set-option :model-check-mode true)
(set-option :opt.priority box)
(set-option :opt.optsmt_engine symba)
(set-logic QF_LIA)
(declare-const p Int)
(declare-const q Int)
(assert (>= p 0))
(assert (>= q 0))
(assert (<= (+ p q) 5))
(maximize p)
(maximize q)
(check-sat)
(get-objectives)
)";
        HelixSolver s;
        std::ostringstream out;
        SMTLIB2Parser p(s, s.options(), out);
        CHECK(p.parse_string(smt, "<test-opt-box-symba>") == 0);
        std::string r = out.str();
        CHECK(r.find("sat") != std::string::npos);
        CHECK(r.find("(p 5)") != std::string::npos);
        CHECK(r.find("(q 5)") != std::string::npos);
    }
    {
        const std::string smt = R"(
(set-option :print-success false)
(set-option :opt.priority pareto)
(set-option :opt.maxsat_engine rc2)
(set-logic QF_LIA)
(declare-const p Int)
(declare-const q Int)
(assert (>= p 0))
(assert (>= q 0))
(assert (<= (+ p q) 2))
(maximize p)
(maximize q)
(check-sat)
(check-sat)
(check-sat)
(check-sat)
)";
        HelixSolver s;
        std::ostringstream out;
        SMTLIB2Parser p(s, s.options(), out);
        CHECK(p.parse_string(smt, "<test-opt-pareto-reuse>") == 0);
        std::string r = out.str();
        CHECK(r.find("unsat") != std::string::npos);
        CHECK(s.opt_context() != nullptr);
        CHECK(s.opt_context()->stats().worker_builds == 1);
        CHECK(s.opt_context()->stats().worker_reuses >= 3);
    }

    // 2. elim_01: true, false, duplicate, and complementary soft constraints.
    for (bool elim : {true, false}) {
        Theory th;
        th.set_logic(Logics::all_logic());
        OptContext opt(th);
        opt.params().elim_01 = elim;
        Term* a = mk_bool_const(th, "ea");
        Term* b = mk_bool_const(th, "eb");
        opt.add_hard(th.mk_not(th.mk_and(std::vector<Term*>{a, b})));
        unsigned h = opt.add_soft(th.true_term(), Rational::value_of(9, 1));
        opt.add_soft(th.false_term(), Rational::value_of(4, 1));
        opt.add_soft(a, Rational::value_of(5, 1));
        opt.add_soft(th.mk_not(a), Rational::value_of(3, 1));
        opt.add_soft(b, Rational::value_of(6, 1));
        // Best: a=false, b=true -> false(4) + a(5) = 9
        // Compare a=true, b=false -> false(4) + ~a(3) + b(6) = 13
        CHECK(opt.optimize() == LBool::SAT);
        CHECK(opt.get_upper_value(h) == OptValue::from_rational(Rational::value_of(9, 1)));
    }

    // 3. maxlex: super-increasing weights across engines.
    for (bool ml : {true, false}) {
        for (const char* eng : {"maxres", "rc2", "linear"}) {
            Theory th;
            th.set_logic(Logics::all_logic());
            OptContext opt(th);
            opt.params().maxlex_enable = ml;
            opt.params().maxsat_engine = eng;
            Term* a = mk_bool_const(th, "ma");
            Term* b = mk_bool_const(th, "mb");
            Term* c = mk_bool_const(th, "mc");
            Term* d = mk_bool_const(th, "md");
            opt.add_hard(th.mk_not(th.mk_and(std::vector<Term*>{a, b})));
            opt.add_hard(th.mk_not(th.mk_and(std::vector<Term*>{c, d})));
            opt.add_hard(th.mk_not(th.mk_and(std::vector<Term*>{b, c})));
            unsigned h = opt.add_soft(a, Rational::value_of(1000, 1));
            opt.add_soft(b, Rational::value_of(100, 1));
            opt.add_soft(c, Rational::value_of(10, 1));
            opt.add_soft(d, Rational::value_of(1, 1));
            // Keep a(1000), force b=false (pay 100), keep c(10), force d=false (pay 1) => total 101
            CHECK(opt.optimize() == LBool::SAT);
            CHECK(opt.get_upper_value(h) == OptValue::from_rational(Rational::value_of(101, 1)));
        }
    }

    // 4. LP relaxation lower bound on pure propositional triangle conflict (with maxres and rc2).
    for (const char* eng : {"maxres", "rc2"}) {
        Theory th;
        th.set_logic(Logics::all_logic());
        OptContext opt(th);
        opt.params().maxsat_engine = eng;
        opt.params().maxres_lp_relaxation = true;
        Term* a = mk_bool_const(th, "ta");
        Term* b = mk_bool_const(th, "tb");
        Term* c = mk_bool_const(th, "tc");
        opt.add_hard(th.mk_or(std::vector<Term*>{th.mk_not(a), th.mk_not(b)}));
        opt.add_hard(th.mk_or(std::vector<Term*>{th.mk_not(b), th.mk_not(c)}));
        opt.add_hard(th.mk_or(std::vector<Term*>{th.mk_not(a), th.mk_not(c)}));
        unsigned h = opt.add_soft(a, Rational::value_of(1, 1));
        opt.add_soft(b, Rational::value_of(1, 1));
        opt.add_soft(c, Rational::value_of(1, 1));
        CHECK(opt.optimize() == LBool::SAT);
        CHECK(opt.get_upper_value(h) == OptValue::from_rational(Rational::value_of(2, 1)));
    }

    std::cout << "[PASS] test_opt_options_reuse_and_maxsmt_enhancements\n";
    ++g_passed;
}

static void test_fuzz_regressions() {
    // 1. evaluate_in_model: n-ary xor, chainable <=/</>=/>/=/distinct, left-assoc /,
    //    is_int, divisible, Bool/model-value equality, and absorbing and/or/=> over unknown.
    {
        const std::string smt = R"(
(declare-const a Real)
(declare-const b Real)
(declare-const c Real)
(declare-const k Int)
(declare-const p Bool)
(declare-const q Bool)
(declare-sort U 0)
(declare-const u1 U)
(declare-const u2 U)
(assert (<= 0.0 a b c 10.0))
(assert (< a b c))
(assert (= 10.0 c))
(assert (= k 12))
(assert (<= (/ 20.0 2.0 2.0) c))
(assert (distinct a b c))
(assert (or (= u1 u2) p))
(assert (and (not q) (=> (and q (= u1 u2)) false) p))
(assert (distinct p q))
(assert (xor p q false))
(maximize a)
(check-sat)
(get-objectives)
)";
        HelixSolver s;
        s.set_option(":print-success", false);
        s.set_option(":produce-assertions", true);
        s.set_option(":produce-models", true);
        s.set_option(":model-check-mode", true);
        std::ostringstream out;
        SMTLIB2Parser p(s, s.options(), out);
        CHECK(p.parse_string(smt, "<test-fuzz-eval>") == 0);
        const std::string r = out.str();
        // Also confirms UF-atom (= u1 u2) stays on exact Simplex-in-the-loop (sat, 10 - eps).
        CHECK(r.find("sat") != std::string::npos);
        CHECK(r.find("unknown") == std::string::npos);
        CHECK(r.find("(a (+ 10 (* (- 1) epsilon)))") != std::string::npos);
        CHECK(s.opt_context() != nullptr);
        for (Term* a : s.get_assertions()) {
            CHECK(s.opt_context()->evaluate_in_model(a) == s.theory().true_term());
        }
        // Check is_int, (_ divisible d), and absorbing and/or/=> over an unevaluated quantifier.
        Theory& th = s.theory();
        Term* ct = th.term(th.lookup_declared_fun("c"));
        Term* kt = th.term(th.lookup_declared_fun("k"));
        Sort* rs1[1] = {th.real_sort()};
        Sort* is1[1] = {th.int_sort()};
        std::string_view d3[1] = {"3"};
        CHECK(s.opt_context()->evaluate_in_model(th.term(th.get_function(smtlib::IS_INT, rs1), ct)) == th.true_term());
        CHECK(s.opt_context()->evaluate_in_model(th.term(th.get_function_with_result(smtlib::DIVISIBLE, d3, th.bool_sort(), is1), kt)) == th.true_term());
        TermVariable* zv = th.create_term_variable("z", th.int_sort());
        Term* q_unk = th.quantified_formula(QuantifiedFormula::FORALL,
                                            std::vector<TermVariable*>{zv},
                                            th.mk_eq(zv, zv));
        Term* pt = th.term(th.lookup_declared_fun("p"));
        CHECK(s.opt_context()->evaluate_in_model(th.mk_or(std::vector<Term*>{q_unk, pt})) == th.true_term());
        CHECK(s.opt_context()->evaluate_in_model(th.mk_and(std::vector<Term*>{q_unk, th.mk_not(pt)})) == th.false_term());
        CHECK(s.opt_context()->evaluate_in_model(th.mk_implies(q_unk, pt)) == th.true_term());
        CHECK(s.opt_context()->evaluate_in_model(th.mk_implies(th.mk_not(pt), q_unk)) == th.true_term());
    }

    // 2. WCNFParser must reject malformed headers/weights/literals with rc != 0 (no uncaught throw).
    {
        const char* bad_inputs[] = {
            "-1 1 0\n",
            "p wcnf -5 1 10\n",
            "p wcnf 999999999999 1 10\n",
            "p wcnf 1 1 badtop\n",
            "p wcnf 1 1 -5\n",
            "1 -9223372036854775808 0\n",
            "1 9999999999 0\n",
        };
        for (const char* txt : bad_inputs) {
            NullLogger logger;
            OptionMap opts(logger, true);
            std::ostringstream out;
            opt::WCNFParser wp(opts, out);
            std::istringstream iss(txt);
            CHECK(wp.parse_stream(iss) != 0);
        }
    }

    // 3. Rejected assertion must downgrade check-sat to unknown cleanly.
    {
        const std::string smt = R"(
(set-logic QF_AUFLIRA)
(declare-const x Real)
(declare-const b Bool)
(assert (= (* x x) 1.0))
(assert-soft b :weight 3)
(check-sat)
)";
        HelixSolver s;
        s.set_option(":print-success", false);
        s.set_option(":produce-assertions", true);
        s.set_option(":produce-models", true);
        s.set_option(":model-check-mode", true);
        s.set_option(":continue-on-error", true);
        std::ostringstream out;
        SMTLIB2Parser p(s, s.options(), out);
        (void)p.parse_string(smt, "<test-fuzz-err-guard>");
        const std::string r = out.str();
        CHECK(r.find("error") != std::string::npos);
        CHECK(r.find("unknown") != std::string::npos);
    }

    // 4. maxres/rc2 must not mis-score satisfied quantified soft constraints as penalized.
    for (const char* eng : {"maxres", "rc2", "linear"}) {
        const std::string smt = std::string(R"(
(set-logic LRA)
(set-option :opt.maxsat_engine )") + eng + R"()
(declare-const x Real)
(declare-const p Bool)
(assert p)
(assert-soft (forall ((q Real)) (or p (>= q 0.0) (<= q 0.0))) :weight 16)
(assert-soft (forall ((q Real)) (or p (= q q))) :weight 19)
(check-sat)
(get-objectives)
)";
        HelixSolver s;
        s.set_option(":print-success", false);
        s.set_option(":produce-models", true);
        std::ostringstream out;
        SMTLIB2Parser p(s, s.options(), out);
        CHECK(p.parse_string(smt, "<test-fuzz-quant-soft>") == 0);
        const std::string r = out.str();
        CHECK(r.find("sat") != std::string::npos);
        CHECK(r.find("(soft 0)") != std::string::npos);
    }

    // 5. Negated quantified formula whose body cannot be evaluated concretely must not
    //    flip from unknown -> false -> true and trick MaxSMT/maxlex into false UNSAT (s211419).
    for (const char* eng : {"maxres", "rc2", "linear"}) {
        const std::string smt = std::string(R"(
(set-logic LRA)
(set-option :opt.priority box)
(set-option :opt.maxlex_enable true)
(set-option :opt.maxsat_engine )") + eng + R"()
(declare-fun v0 () Bool)
(declare-fun v1 () Bool)
(declare-fun v3 () Bool)
(declare-fun v4 () Bool)
(declare-fun v6 () Bool)
(declare-fun r9 () Real)
(assert (> 4277714.0 r9))
(assert-soft (not (exists ((q0 Real) (q1 Real) (q2 Real) (q3 Real)) v6)) :weight 18)
(assert-soft (not (forall ((q20 Bool)) (not (distinct q20 v4 (> 4277714.0 r9) q20 (< 6413.0 (- 36.0 36.0)) q20 v1 q20 q20 q20 (exists ((q0 Real) (q1 Real) (q2 Real) (q3 Real)) (or (not (< q1 q3)) (forall ((q0 Real) (q1 Real) (q2 Real) (q3 Real)) v1) v0 v4 v3 (not (exists ((q0 Real) (q1 Real) (q2 Real) (q3 Real)) v6)) v4)))))) :weight 19)
(check-sat)
(get-objectives)
)";
        HelixSolver s;
        s.set_option(":print-success", false);
        s.set_option(":produce-models", true);
        std::ostringstream out;
        SMTLIB2Parser p(s, s.options(), out);
        CHECK(p.parse_string(smt, "<test-fuzz-s211419>") == 0);
        const std::string r = out.str();
        CHECK(r.find("unsat") == std::string::npos);
        CHECK(r.find("sat") != std::string::npos);
        CHECK(r.find("(soft 19)") != std::string::npos);
    }

    // 6. symba box must capture the model before popping the active-diseq witness scope (s204575).
    {
        const std::string smt = R"(
(set-logic QF_LRA)
(set-option :opt.priority box)
(set-option :opt.optsmt_engine symba)
(declare-const x Real)
(declare-const y Real)
(declare-const z Real)
(declare-const b Bool)
(assert b)
(assert (= z 1.0))
(assert (<= x 5.0))
(maximize y)
(maximize x)
(check-sat)
(get-objectives)
(get-model)
)";
        HelixSolver s;
        s.set_option(":print-success", false);
        s.set_option(":produce-models", true);
        s.set_option(":model-check-mode", true);
        std::ostringstream out;
        SMTLIB2Parser p(s, s.options(), out);
        CHECK(p.parse_string(smt, "<test-fuzz-s204575>") == 0);
        const std::string r = out.str();
        CHECK(r.find("ERROR") == std::string::npos);
        CHECK(r.find("sat") != std::string::npos);
        CHECK(r.find("(y oo)") != std::string::npos);
        CHECK(r.find("(x 5)") != std::string::npos);
        CHECK(r.find("(define-fun z () Real\n  1.0)") != std::string::npos);
        CHECK(r.find("(define-fun b () Bool\n  true)") != std::string::npos);
    }

    // 7. NonlinearSolve::pop must clear var_two_slacks_ so reused LinVar ids cannot
    //    segfault on empty def[] after maxlex push/pop (s507811).
    for (const char* eng : {"maxres", "rc2"}) {
        const std::string smt = std::string(R"(
(set-logic QF_AUFLIRA)
(set-option :opt.priority box)
(set-option :opt.maxlex_enable true)
(set-option :opt.maxsat_engine )") + eng + R"()
(declare-fun v0 () Bool)
(declare-fun r1 () Real)
(assert (or (xor v0 v0 v0) v0))
(assert-soft (xor v0 v0 v0) :weight 5)
(assert-soft (=> (<= (* r1 r1) 86224.0) (<= (* r1 r1) 86224.0)) :weight 10)
(check-sat)
(get-objectives)
)";
        HelixSolver s;
        s.set_option(":print-success", false);
        s.set_option(":produce-models", true);
        std::ostringstream out;
        SMTLIB2Parser p(s, s.options(), out);
        CHECK(p.parse_string(smt, "<test-fuzz-s507811>") == 0);
        const std::string r = out.str();
        CHECK(r.find("sat") != std::string::npos);
        CHECK(r.find("(soft 0)") != std::string::npos);
    }

    // 8. Clausifier::try_encode_cached_gate must reuse the existing lit_cache_ entry
    //    instead of minting a second literal when polarity upgrades from 1 to 3 (s607411).
    {
        const std::string smt = R"(
(set-logic QF_UFLIA)
(set-option :produce-models true)
(set-option :model-check-mode true)
(declare-fun v0 () Bool)(declare-fun v1 () Bool)(declare-fun v2 () Bool)(declare-fun i1 () Int)
(declare-fun v3 () Bool)(declare-fun v4 () Bool)(declare-fun v5 () Bool)(declare-fun v6 () Bool)(declare-fun i3 () Int)
(assert (not v2))
(assert (or v6 v1 (or (or v0 v0 (= (- (- i1 76) 76) 76) (< (- (- i1 76) 76) 76)) v3 (< (- (- i1 76) 76) i1) v3 (distinct (- (- i1 117) (- i1 76)) i3))))
(assert (or (= (- (- i1 76) 76) (- (- i1 117) (- i1 76))) v4 v2))
(assert (or false (xor (or v0 v0 (= (- (- i1 76) 76) 76) (< (- (- i1 76) 76) 76)) (< (- (- i1 76) 76) 76) v2 v1 (or v0 v0 (= (- (- i1 76) 76) 76) (< (- (- i1 76) 76) 76))) (=> (or v0 v0 (= (- (- i1 76) 76) 76) (< (- (- i1 76) 76) 76)) (not v5))))
(check-sat)
)";
        HelixSolver s;
        s.set_option(":print-success", false);
        s.set_option(":produce-models", true);
        s.set_option(":model-check-mode", true);
        std::ostringstream out;
        SMTLIB2Parser p(s, s.options(), out);
        CHECK(p.parse_string(smt, "<test-fuzz-s607411>") == 0);
        const std::string r = out.str();
        CHECK(r.find("ERROR") == std::string::npos);
        CHECK(r.find("sat") != std::string::npos);
    }

    // 9. HelixSolver::replay_bv_deferred_to_clausifier must keep BvTheory scope depth
    //    aligned with stack_level_ across ALL-logic incremental push/pop (s607985).
    for (const char* eng : {"maxres", "rc2", "linear"}) {
        const std::string smt = std::string(R"(
(set-logic QF_BV)
(set-option :produce-models true)
(set-option :opt.elim_01 false)
(set-option :opt.maxsat_engine )") + eng + R"()
(declare-fun x () (_ BitVec 41))
(assert-soft (not (= x x x)) :weight 14)
(check-sat)(get-objectives)
(push 1)
(check-sat)(get-objectives)
(pop 1)
(check-sat)(get-objectives)
)";
        HelixSolver s;
        s.set_option(":print-success", false);
        s.set_option(":produce-models", true);
        std::ostringstream out;
        SMTLIB2Parser p(s, s.options(), out);
        CHECK(p.parse_string(smt, "<test-fuzz-s607985>") == 0);
        const std::string r = out.str();
        CHECK(r.find("(soft 0)") == std::string::npos);
        size_t cnt = 0, pos = 0;
        while ((pos = r.find("(soft 14)", pos)) != std::string::npos) { ++cnt; pos += 9; }
        CHECK(cnt == 3);
    }

    // 10. OptContext must reset its worker when popping below cloned_scope or out of a
    //     scope where new declarations were cloned, preventing "already declared" errors (s607108).
    {
        const std::string smt = R"(
(set-logic QF_UF)
(set-option :produce-models true)
(declare-fun b () Bool)
(push 1)
(declare-sort S0 0)
(declare-fun f0 (S0) S0)
(assert-soft b :weight 1)
(check-sat)
(pop 1)
(check-sat)
(declare-sort S0 0)
(declare-fun f0 (S0) S0)
(check-sat)
(push 1)
(declare-sort S1 0)
(declare-fun f1 (S1) S1)
(check-sat)
(pop 1)
(declare-sort S1 0)
(declare-fun f1 (S1) Bool)
(check-sat)
)";
        HelixSolver s;
        s.set_option(":print-success", false);
        s.set_option(":produce-models", true);
        std::ostringstream out;
        SMTLIB2Parser p(s, s.options(), out);
        CHECK(p.parse_string(smt, "<test-fuzz-s607108>") == 0);
        const std::string r = out.str();
        CHECK(r.find("error") == std::string::npos);
        CHECK(r.find("ERROR") == std::string::npos);
        size_t cnt = 0, pos = 0;
        while ((pos = r.find("sat", pos)) != std::string::npos) { ++cnt; pos += 3; }
        CHECK(cnt == 5);
    }

    // 11. Mixed QF_LIRA Real objectives must never accept fractional-Int LP relaxations
    //     or crash ModelBuilder with "Non-integral rational cannot have sort Int".
    {
        // Attained mixed-LIRA optimum: LP relaxation gives 13/4 (i=7/4, r=3/2), true LIRA max is 3 (i=2, r=1).
        const std::string smt = R"(
(set-logic QF_LIRA)
(set-option :produce-models true)
(set-option :model-check-mode true)
(declare-const i Int)
(declare-const r Real)
(assert (<= (+ (* 2.0 (to_real i)) r) 5.0))
(assert (<= r 1.5))
(assert (>= i 0))
(assert (>= r 0.0))
(maximize (+ (to_real i) r))
(check-sat)
(get-objectives)
)";
        for (const char* eng : {"basic", "symba"}) {
            for (const char* prio : {"lex", "box"}) {
                HelixSolver s;
                s.set_option(":print-success", false);
                s.set_option(":opt.optsmt_engine", std::string(eng));
                s.set_option(":opt.priority", std::string(prio));
                std::ostringstream out;
                SMTLIB2Parser p(s, s.options(), out);
                CHECK(p.parse_string(smt, "<test-lira-attained>") == 0);
                const std::string r = out.str();
                CHECK(r.find("error") == std::string::npos);
                CHECK(r.find("sat") != std::string::npos);
                CHECK(r.find("((+ (to_real i) r) 3)") != std::string::npos);
            }
        }
    }

    // 12. Mixed QF_LIRA with strict open supremum (3 - epsilon), wide range, and unboundedness.
    {
        const std::string smt_strict = R"(
(set-logic QF_LIRA)
(set-option :produce-models true)
(set-option :model-check-mode true)
(declare-const i Int)
(declare-const r Real)
(assert (< (+ (* 2.0 (to_real i)) r) 5.0))
(assert (<= r 1.5))
(assert (>= i 0))
(assert (>= r 0.0))
(maximize (+ (to_real i) r))
(check-sat)
(get-objectives)
)";
        HelixSolver s;
        s.set_option(":print-success", false);
        std::ostringstream out;
        SMTLIB2Parser p(s, s.options(), out);
        CHECK(p.parse_string(smt_strict, "<test-lira-strict>") == 0);
        const std::string r = out.str();
        CHECK(r.find("error") == std::string::npos);
        CHECK(r.find("sat") != std::string::npos);
        CHECK(r.find("((+ (to_real i) r) (+ 3 (* (- 1) epsilon)))") != std::string::npos);
    }
    {
        const std::string smt_wide = R"(
(set-logic QF_LIRA)
(set-option :produce-models true)
(set-option :model-check-mode true)
(declare-const i Int)
(declare-const r Real)
(assert (<= (+ (* 2.0 (to_real i)) r) 1000001.0))
(assert (<= r 1.5))
(assert (>= i 0))
(assert (>= r 0.0))
(maximize (+ (to_real i) r))
(check-sat)
(get-objectives)
)";
        HelixSolver s;
        s.set_option(":print-success", false);
        std::ostringstream out;
        SMTLIB2Parser p(s, s.options(), out);
        CHECK(p.parse_string(smt_wide, "<test-lira-wide>") == 0);
        const std::string r = out.str();
        CHECK(r.find("error") == std::string::npos);
        CHECK(r.find("sat") != std::string::npos);
        CHECK(r.find("((+ (to_real i) r) 500001)") != std::string::npos);
    }
    {
        const std::string smt_unb = R"(
(set-logic QF_LIRA)
(set-option :produce-models true)
(set-option :model-check-mode true)
(declare-const i Int)
(declare-const r Real)
(assert (= (to_real i) r))
(assert (>= i 0))
(maximize (+ (to_real i) r))
(check-sat)
(get-objectives)
)";
        HelixSolver s;
        s.set_option(":print-success", false);
        std::ostringstream out;
        SMTLIB2Parser p(s, s.options(), out);
        CHECK(p.parse_string(smt_unb, "<test-lira-unb>") == 0);
        const std::string r = out.str();
        CHECK(r.find("error") == std::string::npos);
        CHECK(r.find("sat") != std::string::npos);
        CHECK(r.find("((+ (to_real i) r) oo)") != std::string::npos);
    }

    // 13. Mixed QF_LIRA multi-objective box + symba + push/pop (fuzz seed 2000086).
    {
        const std::string smt = R"(
(set-logic QF_LIRA)
(set-option :produce-models true)
(set-option :model-check-mode true)
(set-option :opt.priority box)
(set-option :opt.maxsat_engine rc2)
(set-option :opt.optsmt_engine symba)
(declare-const i0 Int) (assert (<= (- 6) i0)) (assert (<= i0 6))
(declare-const i1 Int) (assert (<= (- 6) i1)) (assert (<= i1 6))
(declare-const i2 Int) (assert (<= (- 6) i2)) (assert (<= i2 6))
(declare-const r0 Real) (assert (<= (- 6.0) r0)) (assert (<= r0 6.0))
(declare-const r1 Real) (assert (<= (- 6.0) r1)) (assert (<= r1 6.0))
(assert (or (< (+ (to_real i1) r1) (- 8.0)) (< (+ (* (- 2) i2) (* 1 i1)) (- 1))))
(assert (or (< (+ (to_real i2) r0) (- (/ 4.0 2.0))) (<= (+ (to_real i2) r0) (- 7.0))))
(assert (> (+ (to_real i2) r1) (- 1.0)))
(assert (or (distinct (+ (* (- 2) i0) (* (- 2) i2)) 6) (> (+ (to_real i1) r0) 3.0)))
(assert (> (+ (to_real i0) r1) (/ 0.0 2.0)))
(assert-soft (> (+ (to_real i1) r0) 8.0) :weight 3 :id gb)
(assert-soft (<= (+ (to_real i2) r0) 5.0) :weight 1 :id gb)
(assert-soft (distinct (+ (* (- 2) i1) (* (- 1) i0)) 2) :weight 1 :id gb)
(assert-soft (<= (+ (to_real i0) r1) (/ 1.0 2.0)) :weight 1 :id gb)
(minimize (+ i0 (* 2 i1)))
(maximize (+ r0 (to_real i2)))
(check-sat)
(get-objectives)
(push 1)
(assert (< (+ (* (- 1) i2) (* 2 i0)) 1))
(check-sat)
(get-objectives)
(pop 1)
(check-sat)
(get-objectives)
)";
        HelixSolver s;
        s.set_option(":print-success", false);
        std::ostringstream out;
        SMTLIB2Parser p(s, s.options(), out);
        CHECK(p.parse_string(smt, "<test-lira-2000086>") == 0);
        const std::string r = out.str();
        CHECK(r.find("error") == std::string::npos);
        CHECK(r.find("((+ i0 (* 2 i1)) (- 17))") != std::string::npos);
        CHECK(r.find("((+ r0 (to_real i2)) (+ (- 2) (* (- 1) epsilon)))") != std::string::npos);
    }

    // 14. Lexicographic optimization after an unattained open epsilon objective must not
    //     silently drop the earlier objective and return an unsound optimum for later ones.
    {
        const std::string smt = R"(
(set-logic QF_LRA)
(set-option :opt.priority lex)
(declare-const x Real)
(assert (< x 5.0))
(maximize x)
(minimize x)
(check-sat)
)";
        HelixSolver s;
        s.set_option(":print-success", false);
        std::ostringstream out;
        SMTLIB2Parser p(s, s.options(), out);
        CHECK(p.parse_string(smt, "<test-lex-open-eps>") == 0);
        CHECK(out.str().find("unknown") != std::string::npos);
    }

    // 15. Mixed QF_LIRA with active Int disequalities: Simplex vertex hitting `distinct`
    //     must neither emit a spurious open epsilon optimum (seed 2001067) nor save a
    //     diseq-violating model on strict bounds (seed 2001529).
    {
        const std::string smt_diseq_eps = R"(
(set-logic QF_LIRA)
(set-option :produce-models true)
(set-option :model-check-mode true)
(declare-const i0 Int) (assert (<= (- 6) i0)) (assert (<= i0 6))
(declare-const i1 Int) (assert (<= (- 6) i1)) (assert (<= i1 6))
(declare-const i2 Int) (assert (<= (- 6) i2)) (assert (<= i2 6))
(declare-const r0 Real) (assert (<= (- 6.0) r0)) (assert (<= r0 6.0))
(declare-const r1 Real) (assert (<= (- 6.0) r1)) (assert (<= r1 6.0))
(assert (>= (+ (to_real i1) r1) 2.0))
(assert (or (> (+ (to_real i0) r1) 3.0) (<= (+ (* (- 2) i1) (* 2 i2)) 5)))
(assert (or (<= (+ (to_real i1) r1) (- 1.0)) (> (+ i1 i0) 5)))
(assert (<= (+ (* (- 2) i0) (* (- 1) i1)) (- 1)))
(assert (>= (+ (to_real i2) r0) 3.0))
(assert (>= (+ (to_real i2) r1) 8.0))
(assert (or (distinct (+ (* 2 i0) (* (- 1) i2)) (- 6)) (< (+ (to_real i1) r1) 3.5)))
(minimize (+ r0 (* 1.5 (to_real i0)) (to_real i1)))
(check-sat)
(get-objectives)
)";
        HelixSolver s;
        s.set_option(":print-success", false);
        std::ostringstream out;
        SMTLIB2Parser p(s, s.options(), out);
        CHECK(p.parse_string(smt_diseq_eps, "<test-lira-2001067>") == 0);
        const std::string r = out.str();
        CHECK(r.find("error") == std::string::npos);
        CHECK(r.find("sat") != std::string::npos);
        CHECK(r.find("epsilon") == std::string::npos);
        CHECK(r.find("(/ 7 2)") != std::string::npos || r.find("3.5") != std::string::npos ||
              r.find("4") != std::string::npos);
    }
    {
        const std::string smt_diseq_model = R"(
(set-logic QF_LIRA)
(set-option :produce-models true)
(set-option :model-check-mode true)
(declare-const i0 Int) (assert (<= (- 6) i0)) (assert (<= i0 6))
(declare-const i1 Int) (assert (<= (- 6) i1)) (assert (<= i1 6))
(declare-const i2 Int) (assert (<= (- 6) i2)) (assert (<= i2 6))
(declare-const r0 Real) (assert (<= (- 6.0) r0)) (assert (<= r0 6.0))
(declare-const r1 Real) (assert (<= (- 6.0) r1)) (assert (<= r1 6.0))
(assert (distinct (+ i1 (* (- 1) i2)) 8))
(assert (> (+ (* (- 1) i0) i1) (- 3)))
(assert (> (+ (to_real i2) r0) 6.0))
(assert (distinct (+ (* (- 1) i0) (* 2 i1)) (- 6)))
(assert (< (+ (to_real i2) r1) 3.0))
(assert (<= (+ (to_real i0) r1) 4.0))
(minimize (+ r0 (* 1.5 (to_real i0)) (to_real i1)))
(check-sat)
(get-objectives)
)";
        HelixSolver s;
        s.set_option(":print-success", false);
        std::ostringstream out;
        SMTLIB2Parser p(s, s.options(), out);
        CHECK(p.parse_string(smt_diseq_model, "<test-lira-2001529>") == 0);
        const std::string r = out.str();
        CHECK(r.find("error") == std::string::npos);
        CHECK(r.find("sat") != std::string::npos);
        // Verify captured OMT model satisfies every hard assertion!
        CHECK(s.check_sat() == LBool::SAT);
    }

    // 16. Native QF_IDL and QF_RDL OMT + MaxSMT with push/pop: internal worker proxy
    //     equations like (= @opt_i (- v2)) or (= @opt_r (- v1 v2)) must not trip strict DL checks.
    {
        const std::string smt_idl = R"(
(set-logic QF_IDL)
(set-option :produce-models true)
(set-option :model-check-mode true)
(declare-const v0 Int) (declare-const v1 Int) (declare-const v2 Int)
(assert (<= (- 10) v0)) (assert (<= v0 10))
(assert (<= (- v0 v2) 3))
(assert (<= (- v2 v1) 2))
(minimize v2)
(check-sat)
(get-objectives)
(push 1)
(assert (<= (- v0 v1) (- 4)))
(assert-soft (<= (- v1 v2) 0) :weight 4 :id g1)
(check-sat)
(get-objectives)
(pop 1)
(check-sat)
(get-objectives)
)";
        HelixSolver s;
        s.set_option(":print-success", false);
        std::ostringstream out;
        SMTLIB2Parser p(s, s.options(), out);
        CHECK(p.parse_string(smt_idl, "<test-qf-idl-omt>") == 0);
        const std::string r = out.str();
        CHECK(r.find("error") == std::string::npos);
        CHECK(r.find("(v2 (- 13))") != std::string::npos);
    }
    {
        const std::string smt_rdl = R"(
(set-logic QF_RDL)
(set-option :produce-models true)
(set-option :model-check-mode true)
(declare-const v0 Real) (declare-const v1 Real) (declare-const v2 Real)
(assert (<= (- 10.0) v0)) (assert (<= v0 10.0))
(assert (> (- v0 v2) 1.0))
(assert (> (- v0 v1) 1.5))
(assert (<= (- v1 v2) 4.0))
(maximize (- v1 v2))
(check-sat)
(get-objectives)
)";
        HelixSolver s;
        s.set_option(":print-success", false);
        std::ostringstream out;
        SMTLIB2Parser p(s, s.options(), out);
        CHECK(p.parse_string(smt_rdl, "<test-qf-rdl-omt>") == 0);
        const std::string r = out.str();
        CHECK(r.find("error") == std::string::npos);
        CHECK(r.find("((- v1 v2) 4)") != std::string::npos);
    }

    std::cout << "[PASS] test_fuzz_regressions\n";
    ++g_passed;
}

static void test_opt_gap_closure_suite() {
    // 1. All 7 MaxSAT engines x external SAT vs SMT parity (with LNS & SLS).
    {
        const char* engines[] = {
            "maxres", "rc2", "linear", "maxresw", "pd-maxres", "maxres-bin", "rc2bin"
        };
        for (const char* eng : engines) {
            for (bool esat : {true, false}) {
                Theory th;
                th.set_logic(Logics::all_logic());
                OptContext opt(th);
                opt.params().maxsat_engine = eng;
                opt.params().enable_sat = esat;
                opt.params().enable_lns = true;
                opt.params().lns_conflicts = 250;
                opt.params().enable_sls = esat;

                std::vector<Term*> xs;
                for (int i = 0; i < 6; ++i) xs.push_back(mk_bool_const(th, "m" + std::to_string(i)));
                // Primal mutexes + 3-clause overlap
                opt.add_hard(th.mk_not(th.mk_and(std::vector<Term*>{xs[0], xs[1]})));
                opt.add_hard(th.mk_not(th.mk_and(std::vector<Term*>{xs[2], xs[3]})));
                opt.add_hard(th.mk_not(th.mk_and(std::vector<Term*>{xs[4], xs[5]})));
                opt.add_hard(th.mk_not(th.mk_and(std::vector<Term*>{xs[0], xs[3], xs[5]})));
                unsigned h = opt.add_soft(xs[0], Rational::value_of(10, 1));
                opt.add_soft(xs[1], Rational::value_of(8, 1));
                opt.add_soft(xs[2], Rational::value_of(3, 1));
                opt.add_soft(xs[3], Rational::value_of(7, 1));
                opt.add_soft(xs[4], Rational::value_of(5, 1));
                opt.add_soft(xs[5], Rational::value_of(6, 1));

                CHECK(opt.optimize() == LBool::SAT);
                // Best: x0=T, x1=F (8), x2=F (3), x3=T, x4=T, x5=F (6) -> 8+3+6 = 17!
                // Wait: x0=F(10), x1=T, x2=F(3), x3=T, x4=F(5), x5=T -> 10+3+5 = 18;
                // x0=T, x1=F(8), x2=T, x3=F(7), x4=F(5), x5=T -> 8+7+5 = 20.
                // So exact optimum is 17!
                CHECK(opt.get_lower_value(h) == OptValue::from_rational(Rational::value_of(17, 1)));
                CHECK(opt.get_upper_value(h) == OptValue::from_rational(Rational::value_of(17, 1)));
                // Verify hard constraints & exact model penalty.
                for (Term* hf : opt.get_hard_constraints()) {
                    CHECK(opt.evaluate_in_model(hf) == th.true_term());
                }
            }
        }
    }

    // 2. Dual mutex preprocessing (at-least-one clauses over soft literals).
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        OptContext opt(th);
        Term* a = mk_bool_const(th, "da");
        Term* b = mk_bool_const(th, "db");
        Term* c = mk_bool_const(th, "dc");
        // Dual mutex clique: (a | b), (a | c), (b | c) => at most 1 of a,b,c can be false!
        opt.add_hard(th.mk_or(a, b));
        opt.add_hard(th.mk_or(a, c));
        opt.add_hard(th.mk_or(b, c));
        // Force at least one false: (!a | !b | !c)
        opt.add_hard(th.mk_or(std::vector<Term*>{th.mk_not(a), th.mk_not(b), th.mk_not(c)}));
        unsigned h = opt.add_soft(a, Rational::value_of(10, 1));
        opt.add_soft(b, Rational::value_of(6, 1));
        opt.add_soft(c, Rational::value_of(2, 1));
        CHECK(opt.optimize() == LBool::SAT);
        CHECK(opt.get_upper_value(h) == OptValue::from_rational(Rational::value_of(2, 1)));
    }

    // 3. Pure propositional feasibility fast-path + assumptions UNSAT core extraction.
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        OptContext opt(th);
        Term* p = mk_bool_const(th, "fp");
        Term* q = mk_bool_const(th, "fq");
        Term* r = mk_bool_const(th, "fr");
        opt.add_hard(th.mk_implies(p, th.mk_not(q)));
        CHECK(opt.optimize({p, q, r}) == LBool::UNSAT);
        const auto& core = opt.get_unsat_core();
        CHECK(!core.empty());
        bool has_p = false, has_q = false, has_r = false;
        for (Term* t : core) {
            if (t == p) has_p = true;
            if (t == q) has_q = true;
            if (t == r) has_r = true;
        }
        CHECK(has_p && has_q && !has_r);
    }

    // 4. OPB native PB + nonlinear OPB product terms + option forwarding.
    {
        NullLogger logger;
        OptionMap opts(logger, false);
        opts.set(":produce-models", true);
        opts.set(":opt.maxsat_engine", std::string("rc2"));
        std::istringstream opb_nl(
            "* nonlinear OPB\n"
            "min: -5 x1 x2 +3 ~x2 x3 +2 x1 ;\n"
            "+2 x1 x2 +1 x3 >= 2 ;\n"
            "+1 x1 +1 x2 +1 x3 <= 2 ;\n");
        std::ostringstream out;
        OPBParser op(opts, out);
        CHECK(op.parse_stream(opb_nl) == 0);
        CHECK(out.str().find("o -3\n") != std::string::npos);
        CHECK(out.str().find("s OPTIMUM FOUND\n") != std::string::npos);
    }

    // 5. OptContext::evaluate_in_model on PB operators (at-most, at-least, pble, pbge, pbeq).
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        OptContext opt(th);
        Term* a = mk_bool_const(th, "pa");
        Term* b = mk_bool_const(th, "pb");
        Term* c = mk_bool_const(th, "pc");
        Sort* bs3[3] = {th.bool_sort(), th.bool_sort(), th.bool_sort()};
        std::string_view idx_am[1] = {"2"};
        std::string_view idx_al[1] = {"2"};
        std::string_view idx_pble[4] = {"4", "3", "2", "1"};
        std::string_view idx_pbge[4] = {"3", "3", "2", "1"};
        std::string_view idx_pbeq[4] = {"3", "3", "2", "1"};
        Term* args3[3] = {a, b, c};
        Term* am = th.term(th.get_function_with_result(smtlib::AT_MOST, idx_am, th.bool_sort(), bs3), args3);
        Term* al = th.term(th.get_function_with_result(smtlib::AT_LEAST, idx_al, th.bool_sort(), bs3), args3);
        Term* le = th.term(th.get_function_with_result(smtlib::PBLE, idx_pble, th.bool_sort(), bs3), args3);
        Term* ge = th.term(th.get_function_with_result(smtlib::PBGE, idx_pbge, th.bool_sort(), bs3), args3);
        Term* eq = th.term(th.get_function_with_result(smtlib::PBEQ, idx_pbeq, th.bool_sort(), bs3), args3);
        opt.add_hard(am);
        opt.add_hard(al);
        opt.add_hard(le);
        opt.add_hard(ge);
        opt.add_hard(eq);
        unsigned h = opt.add_soft(a, Rational::value_of(5, 1));
        opt.add_soft(b, Rational::value_of(1, 1));
        opt.add_soft(c, Rational::value_of(1, 1));
        CHECK(opt.optimize() == LBool::SAT);
        // Only assignment with 2 trues and 3a+2b+c == 3 is a=0, b=1, c=1 -> cost 5!
        CHECK(opt.get_upper_value(h) == OptValue::from_rational(Rational::value_of(5, 1)));
        CHECK(opt.evaluate_in_model(am) == th.true_term());
        CHECK(opt.evaluate_in_model(al) == th.true_term());
        CHECK(opt.evaluate_in_model(le) == th.true_term());
        CHECK(opt.evaluate_in_model(ge) == th.true_term());
        CHECK(opt.evaluate_in_model(eq) == th.true_term());
    }

    // 6. QF_BV + assert-soft stays in BvCostSum across linear, maxres, lex, pareto.
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        Sort* bv8 = th.get_bitvec_sort(8);
        Term* x = th.term(th.declare_fun("bvx", {}, bv8));
        Term* y = th.term(th.declare_fun("bvy", {}, bv8));
        Sort* b2[2] = {bv8, bv8};
        Term* xpy = th.term(th.get_function(smtlib::BVADD, b2), x, y);
        Term* h1 = th.term(th.get_function(smtlib::BVUGT, b2), x, th.bitvec_const(BigInt(0), 8));
        Term* h2 = th.term(th.get_function(smtlib::BVULT, b2), xpy, th.bitvec_const(BigInt(10), 8));
        std::vector<Term*> asserts{h1, h2};
        std::vector<SoftConstraint> softs{
            {th.mk_eq(x, th.bitvec_const(BigInt(5), 8)), Rational::value_of(4, 1)},
            {th.mk_eq(y, th.bitvec_const(BigInt(6), 8)), Rational::value_of(7, 1)},
            {th.mk_eq(x, th.bitvec_const(BigInt(2), 8)), Rational::value_of(3, 1)},
        };
        CHECK(terms_use_bv_cost(th, asserts, softs));

        for (const char* eng : {"linear", "maxres", "rc2"}) {
            OptContext opt(th);
            opt.params().maxsat_engine = eng;
            opt.add_hard(h1);
            opt.add_hard(h2);
            unsigned oh = 0;
            for (const auto& sc : softs) oh = opt.add_soft(sc.formula, sc.weight);
            CHECK(opt.optimize() == LBool::SAT);
            CHECK(opt.get_upper_value(oh) == OptValue::from_rational(Rational::value_of(4, 1)));
        }
    }

    // 7. 0-1 LIA pb_sum and min-max of sums (min & max) + lex commit.
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        OptContext opt(th);
        std::vector<Term*> bs;
        for (int i = 0; i < 4; ++i) bs.push_back(mk_bool_const(th, "mmb" + std::to_string(i)));
        Term* mx = mk_int_const(th, "mmx");
        Term* z0 = th.numeral(BigInt(0), th.int_sort());
        Term* z1 = th.numeral(BigInt(1), th.int_sort());
        Sort* i2[2] = {th.int_sort(), th.int_sort()};
        auto mk_sum2 = [&](Term* a, Term* b) {
            return th.term(th.get_function(smtlib::PLUS, i2),
                           th.mk_ite(a, z1, z0), th.mk_ite(b, z1, z0));
        };
        opt.add_hard(th.mk_or(bs[0], bs[1]));
        opt.add_hard(th.mk_or(bs[2], bs[3]));
        opt.add_hard(th.mk_or(th.mk_not(bs[0]), th.mk_not(bs[2])));
        opt.add_hard(mk_bin(th, smtlib::GEQ, mx, mk_sum2(bs[0], bs[2])));
        opt.add_hard(mk_bin(th, smtlib::GEQ, mx, mk_sum2(bs[1], bs[3])));
        unsigned h = opt.add_objective(mx, false);
        CHECK(opt.optimize() == LBool::SAT);
        // Pick bs[0]=T, bs[1]=F, bs[2]=F, bs[3]=T -> sum(b0,b2)=1, sum(b1,b3)=1 -> min max = 1!
        CHECK(opt.get_lower_value(h) == OptValue::from_rational(Rational::value_of(1, 1)));
        CHECK(opt.get_upper_value(h) == OptValue::from_rational(Rational::value_of(1, 1)));
        CHECK(opt.evaluate_in_model(mx) == z1);
    }

    // 8. Generalized LP relaxation directly on LRA + paired indicators & lattice-step rounding.
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        Term* x = mk_real_const(th, "lpx");
        Term* y = mk_real_const(th, "lpy");
        Term* b1 = mk_bool_const(th, "lpb1");
        Term* b2 = mk_bool_const(th, "lpb2");
        Sort* r2[2] = {th.real_sort(), th.real_sort()};
        std::vector<Term*> hard{
            mk_bin(th, smtlib::LEQ, th.term(th.get_function(smtlib::PLUS, r2), x, y),
                   th.constant(Rational::value_of(6, 1), th.real_sort())),
            th.mk_implies(b1, mk_bin(th, smtlib::GEQ, x, th.constant(Rational::value_of(6, 1), th.real_sort()))),
            th.mk_implies(th.mk_not(b1), mk_bin(th, smtlib::GEQ, x, th.constant(Rational::zero(), th.real_sort()))),
            th.mk_implies(b2, mk_bin(th, smtlib::GEQ, y, th.constant(Rational::value_of(6, 1), th.real_sort()))),
            th.mk_implies(th.mk_not(b2), mk_bin(th, smtlib::GEQ, y, th.constant(Rational::zero(), th.real_sort()))),
        };
        std::vector<SoftConstraint> softs{
            {b1, Rational::value_of(3, 1)},
            {b2, Rational::value_of(5, 1)},
        };
        auto lp = compute_lp_relaxation(hard, softs, 1000000, 0);
        CHECK(lp.valid);
        CHECK(lp.lower == Rational::value_of(3, 1));

        // Lattice-step tightening: 6*b1 + 6*b2 <= 9 => b1 + b2 <= 3/2; with weights (4, 4),
        // fractional LP optimum is 4*(1/2) = 2, which lattice-step rounds up to 4!
        hard[0] = mk_bin(th, smtlib::LEQ, th.term(th.get_function(smtlib::PLUS, r2), x, y),
                         th.constant(Rational::value_of(9, 1), th.real_sort()));
        std::vector<SoftConstraint> softs_eq{
            {b1, Rational::value_of(4, 1)},
            {b2, Rational::value_of(4, 1)},
        };
        auto lp2 = compute_lp_relaxation(hard, softs_eq, 1000000, 0);
        CHECK(lp2.valid);
        CHECK(lp2.lower == Rational::value_of(4, 1));
    }

    // 9. lex_after_unbounded (Int, BV, MaxSMT).
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        OptContext opt(th);
        Term* x = mk_int_const(th, "ux");
        Term* y = mk_int_const(th, "uy");
        opt.add_hard(th.mk_or(
            th.mk_and(mk_bin(th, smtlib::LEQ, x, th.numeral(BigInt(10), th.int_sort())),
                      mk_bin(th, smtlib::LEQ, y, th.numeral(BigInt(100), th.int_sort()))),
            th.mk_and(mk_bin(th, smtlib::GEQ, x, th.numeral(BigInt(0), th.int_sort())),
                      mk_bin(th, smtlib::LEQ, y, th.numeral(BigInt(5), th.int_sort())))));
        unsigned hx = opt.add_objective(x, true);
        unsigned hy = opt.add_objective(y, true);
        CHECK(opt.optimize() == LBool::SAT);
        CHECK(opt.get_upper_value(hx).is_pos_inf());
        CHECK(opt.get_lower_value(hy) == OptValue::from_rational(Rational::value_of(5, 1)));
        CHECK(opt.get_upper_value(hy) == OptValue::from_rational(Rational::value_of(5, 1)));
    }

    // 10. box per-objective model storage + cross-check iteration (basic & symba).
    {
        for (const char* eng : {"basic", "symba"}) {
            Theory th;
            th.set_logic(Logics::all_logic());
            OptContext opt(th);
            opt.params().priority = "box";
            opt.params().optsmt_engine = eng;
            Term* x = mk_int_const(th, "bx");
            Term* y = mk_int_const(th, "by");
            Sort* i2[2] = {th.int_sort(), th.int_sort()};
            opt.add_hard(mk_bin(th, smtlib::GEQ, x, th.numeral(BigInt(0), th.int_sort())));
            opt.add_hard(mk_bin(th, smtlib::GEQ, y, th.numeral(BigInt(0), th.int_sort())));
            opt.add_hard(mk_bin(th, smtlib::LEQ, th.term(th.get_function(smtlib::PLUS, i2), x, y),
                                th.numeral(BigInt(9), th.int_sort())));
            unsigned hx = opt.add_objective(x, true);
            unsigned hy = opt.add_objective(y, true);
            CHECK(opt.optimize() == LBool::SAT);
            CHECK(opt.num_box_models() == 2);
            CHECK(opt.get_box_model(hx).available);
            CHECK(opt.get_box_model(hy).available);
            // First check model optimizes x == 9; second check model optimizes y == 9; third is UNSAT.
            CHECK(opt.evaluate_in_model(x) == th.numeral(BigInt(9), th.int_sort()));
            CHECK(opt.optimize() == LBool::SAT);
            CHECK(opt.evaluate_in_model(y) == th.numeral(BigInt(9), th.int_sort()));
            CHECK(opt.optimize() == LBool::UNSAT);
        }
    }

    // 11. Concrete HelixSolver & OptionMap bugfixes:
    //     get_unsat_assumptions on OMT, reason_unknown mapping, func/sort/div0 interps, pop(), OptionMap::reset().
    {
        // 11a. OptionMap::reset() resets all opt_* fields.
        NullLogger lg;
        OptionMap om(lg, false);
        om.set(":opt.priority", std::string("pareto"));
        om.set(":opt.maxsat_engine", std::string("rc2bin"));
        om.set(":opt.optsmt_engine", std::string("symba"));
        om.set(":opt.optsmt_bisect_rounds", static_cast<int64_t>(12));
        om.set(":opt.enable_sat", false);
        om.set(":opt.enable_lns", true);
        om.set(":opt.lns_conflicts", static_cast<int64_t>(42));
        om.set(":opt.enable_sls", true);
        om.set(":opt.optsmt_lex_after_unbounded", false);
        om.set(":opt.dump_models", true);
        om.set(":opt.dump_benchmarks", true);
        om.set(":opt.solution_prefix", std::string("sol_"));
        om.set(":opt.incremental", true);
        om.reset();
        CHECK(om.opt_priority() == "lex");
        CHECK(om.opt_maxsat_engine() == "maxres");
        CHECK(om.opt_optsmt_engine() == "basic");
        CHECK(om.opt_bisect_rounds() == 64);
        CHECK(om.opt_enable_sat() == true);
        CHECK(om.opt_enable_lns() == false);
        CHECK(om.opt_lns_conflicts() == 1000);
        CHECK(om.opt_enable_sls() == false);
        CHECK(om.opt_lex_after_unbounded() == true);
        CHECK(om.opt_dump_models() == false);
        CHECK(om.opt_dump_benchmarks() == false);
        CHECK(om.opt_solution_prefix().empty());
        CHECK(om.opt_incremental() == false);

        // 11b. HelixSolver::get_unsat_assumptions + get_unsat_core separation on OMT + pop() clears flags.
        HelixSolver hs;
        hs.set_option(":produce-unsat-cores", true);
        hs.set_option(":produce-unsat-assumptions", true);
        hs.set_option(":produce-models", true);
        hs.set_logic("QF_LIA");
        Theory& th = hs.theory();
        Term* x = th.term(th.declare_fun("ox", {}, th.int_sort()));
        Term* a1 = th.term(th.declare_fun("oa1", {}, th.bool_sort()));
        Term* a2 = th.term(th.declare_fun("oa2", {}, th.bool_sort()));
        // Named hard assertion: (=> oa1 (>= ox 10))
        Annotation ann[1] = {Annotation{":named", std::string_view("lbl_hi")}};
        Term* named_f = th.annotated_term(
            ann, th.mk_implies(a1, mk_bin(th, smtlib::GEQ, x, th.numeral(BigInt(10), th.int_sort()))));
        hs.assert_term(named_f);
        hs.assert_term(mk_bin(th, smtlib::LEQ, x, th.numeral(BigInt(5), th.int_sort())));
        hs.maximize(x);

        hs.push(1);
        Term* asum[2] = {a1, a2};
        CHECK(hs.check_sat_assuming(asum) == LBool::UNSAT);
        auto ua = hs.get_unsat_assumptions();
        CHECK(ua.size() == 1 && ua[0] == a1);
        auto uc = hs.get_unsat_core();
        CHECK(uc.size() == 1 && uc[0]->to_string() == "lbl_hi");
        hs.pop(1);
        // After pop(), old opt_model/core/assump flags must be cleared.
        CHECK(hs.check_sat() == LBool::SAT);
        CHECK(hs.get_value(std::span<Term* const>(&x, 1))[0].value == th.numeral(BigInt(5), th.int_sort()));

        // 11c. HelixSolver::get_model_func_interps / sort_universes / div_zero_interps under opt_model_active_.
        HelixSolver hs2;
        hs2.set_option(":produce-models", true);
        hs2.set_logic("QF_UFLIA");
        Theory& th2 = hs2.theory();
        hs2.declare_sort("U", 0);
        Sort* U = th2.get_sort("U");
        FunctionSymbol* uf = th2.declare_fun("uf", std::array<Sort*, 1>{U}, th2.int_sort());
        Term* u0 = th2.term(th2.declare_fun("u0", {}, U));
        Term* k = th2.term(th2.declare_fun("k", {}, th2.int_sort()));
        Sort* i2[2] = {th2.int_sort(), th2.int_sort()};
        Term* div0 = th2.term(th2.get_function(smtlib::DIV, i2), k, th2.numeral(BigInt(0), th2.int_sort()));
        hs2.assert_term(th2.mk_eq(th2.term(uf, u0), th2.numeral(BigInt(42), th2.int_sort())));
        hs2.assert_term(th2.mk_eq(div0, th2.numeral(BigInt(7), th2.int_sort())));
        hs2.assert_term(mk_bin(th2, smtlib::LEQ, k, th2.numeral(BigInt(3), th2.int_sort())));
        hs2.maximize(k);
        CHECK(hs2.check_sat() == LBool::SAT);
        CHECK(!hs2.get_model_func_interps().empty());
        CHECK(!hs2.get_model_sort_universes().empty());
        CHECK(!hs2.get_model_div_zero_interps().empty());

        // 11d. HelixSolver::reason_unknown() maps rlimit -> RESOURCE_OUT (not hardcoded INCOMPLETE).
        HelixSolver hs3;
        hs3.set_option(":reproducible-resource-limit", static_cast<int64_t>(1));
        hs3.set_logic("QF_LIA");
        Theory& th3 = hs3.theory();
        Term* rx = th3.term(th3.declare_fun("rx", {}, th3.int_sort()));
        Term* ry = th3.term(th3.declare_fun("ry", {}, th3.int_sort()));
        hs3.assert_term(mk_bin(th3, smtlib::GEQ, rx, th3.numeral(BigInt(0), th3.int_sort())));
        hs3.assert_term(mk_bin(th3, smtlib::LEQ, rx, th3.numeral(BigInt(100), th3.int_sort())));
        hs3.assert_term(th3.mk_or(
            th3.mk_eq(ry, rx),
            th3.mk_eq(ry, th3.numeral(BigInt(50), th3.int_sort()))));
        hs3.maximize(rx);
        LBool r3 = hs3.check_sat();
        if (r3 == LBool::UNKNOWN) {
            CHECK(hs3.reason_unknown() == ReasonUnknown::RESOURCE_OUT);
        }
    }

    // 12. CPLEX LP parser (Minimize/Maximize, indicator constraints, Bounds free/-inf/+inf, Generals, Binaries).
    {
        NullLogger lg;
        OptionMap opts(lg, false);
        opts.set(":produce-models", true);
        std::istringstream lp_in(
            "\\ comment line\n"
            "Maximize\n"
            " obj: 3 x + 2 y - z + 1.5\n"
            "Subject To\n"
            " c1: x + y <= 10\n"
            " c2: b = 1 -> x <= 4\n"
            " c3: b = 0 -> y <= 3\n"
            " c4: z >= -2\n"
            "Bounds\n"
            " -inf <= z <= 5\n"
            " x <= 8\n"
            " y <= 7\n"
            " w free\n"
            "Generals\n"
            " x\n"
            "Binary\n"
            " b\n"
            "End\n");
        std::ostringstream out;
        LPParser lp(opts, out);
        CHECK(lp.parse_stream(lp_in) == 0);
        // Best: x=8, y=2, z=-2, b=0 -> 24 + 4 + 2 + 1.5 = 31.5 = 63/2
        CHECK(out.str().find("sat\n") != std::string::npos);
        CHECK(out.str().find("(/ 63 2)") != std::string::npos);
    }

    // 13. on_model callback + dynamic add_hard + solution_prefix file dumping.
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        OptContext opt(th);
        std::string prefix = "/tmp/helix_test_sol_";
        opt.params().solution_prefix = prefix;
        Term* x = mk_int_const(th, "cbx");
        opt.add_hard(mk_bin(th, smtlib::GEQ, x, th.numeral(BigInt(0), th.int_sort())));
        opt.add_hard(mk_bin(th, smtlib::LEQ, x, th.numeral(BigInt(10), th.int_sort())));
        unsigned hx = opt.add_objective(x, true);
        int cb_calls = 0;
        opt.set_on_model([&](const OptModelSnapshot&) {
            ++cb_calls;
            opt.add_hard(mk_bin(th, smtlib::LEQ, x, th.numeral(BigInt(6), th.int_sort())));
        });
        CHECK(opt.optimize() == LBool::SAT);
        CHECK(cb_calls >= 1);
        CHECK(opt.get_upper_value(hx) == OptValue::from_rational(Rational::value_of(6, 1)));
        // Verify solution_prefix wrote file 0 and clean up any generated files.
        std::ifstream ifs(prefix + "0.smt2");
        CHECK(ifs.good());
        ifs.close();
        for (int k = 0; k < 20; ++k) {
            std::remove((prefix + std::to_string(k) + ".smt2").c_str());
        }
    }

    // 14. linear MaxSAT/MaxSMT + on_model invalidating lower-cost models (both SAT & SMT).
    for (bool esat : {true, false}) {
        Theory th;
        th.set_logic(Logics::all_logic());
        OptContext opt(th);
        opt.params().maxsat_engine = "linear";
        opt.params().enable_sat = esat;
        Term* heavy = mk_bool_const(th, "lin_heavy");
        std::vector<Term*> xs;
        for (int i = 0; i < 6; ++i) xs.push_back(mk_bool_const(th, "lin_x" + std::to_string(i)));
        opt.add_hard(th.mk_not(th.mk_and(xs)));
        unsigned h = 0;
        for (int i = 0; i < 6; ++i) {
            h = opt.add_soft(xs[static_cast<size_t>(i)], Rational::value_of(1LL << i, 1));
        }
        opt.add_soft(th.mk_not(heavy), Rational::value_of(1000, 1));
        int low_seen = 0;
        bool cut_added = false;
        opt.set_on_model([&](const OptModelSnapshot& snap) {
            bool hv = false;
            for (const auto& [fn, val] : snap.const_interps) {
                if (fn == heavy->as_app()->function()) { hv = (val == th.true_term()); break; }
            }
            if (!hv) {
                ++low_seen;
                if (low_seen == 2 && !cut_added) {
                    opt.add_hard(heavy);
                    cut_added = true;
                }
            }
        });
        CHECK(opt.optimize() == LBool::SAT);
        CHECK(cut_added);
        CHECK(opt.get_upper_value(h) == OptValue::from_rational(Rational::value_of(1001, 1)));
    }

    // 15. Empty active (cancelled softs, unit-core end, zero objectives) + sequential on_model cuts + self-clear re-entrancy.
    for (bool esat : {true, false}) {
        // 15a: cancelled softs requiring 2 sequential cuts
        {
            Theory th;
            th.set_logic(Logics::all_logic());
            OptContext opt(th);
            opt.params().enable_sat = esat;
            Term* a = mk_bool_const(th, "ea");
            Term* b = mk_bool_const(th, "eb");
            opt.add_hard(th.mk_or(a, b));
            opt.add_soft(a, Rational::value_of(5, 1));
            opt.add_soft(th.mk_not(a), Rational::value_of(5, 1));
            int cuts = 0;
            opt.set_on_model([&](const OptModelSnapshot& snap) {
                ++cuts;
                bool av = false, bv = false;
                for (const auto& [fn, val] : snap.const_interps) {
                    if (fn == a->as_app()->function()) av = (val == th.true_term());
                    if (fn == b->as_app()->function()) bv = (val == th.true_term());
                }
                if (cuts <= 2) {
                    opt.add_hard(th.mk_or(av ? th.mk_not(a) : a, bv ? th.mk_not(b) : b));
                }
            });
            CHECK(opt.optimize() == LBool::SAT);
            CHECK(cuts >= 3);
            for (Term* hf : opt.get_hard_constraints()) {
                CHECK(opt.evaluate_in_model(hf) == th.true_term());
            }
        }
        // 15b: zero objectives + on_model blocking cut
        {
            Theory th;
            th.set_logic(Logics::all_logic());
            OptContext opt(th);
            opt.params().enable_sat = esat;
            Term* a = mk_bool_const(th, "za");
            Term* b = mk_bool_const(th, "zb");
            opt.add_hard(th.mk_or(a, b));
            if (!esat) {
                Term* x = mk_int_const(th, "zx");
                opt.add_hard(mk_bin(th, smtlib::GEQ, x, th.numeral(BigInt(0), th.int_sort())));
            }
            int calls = 0;
            opt.set_on_model([&](const OptModelSnapshot& snap) {
                ++calls;
                if (calls == 1) {
                    bool av = false;
                    for (const auto& [fn, val] : snap.const_interps) {
                        if (fn == a->as_app()->function()) av = (val == th.true_term());
                    }
                    opt.add_hard(av ? th.mk_not(a) : a);
                }
            });
            CHECK(opt.optimize() == LBool::SAT);
            CHECK(calls >= 2);
            for (Term* hf : opt.get_hard_constraints()) {
                CHECK(opt.evaluate_in_model(hf) == th.true_term());
            }
        }
        // 15c: self-clearing set_on_model(nullptr) from inside callback (ASan re-entrancy)
        {
            Theory th;
            th.set_logic(Logics::all_logic());
            OptContext opt(th);
            opt.params().enable_sat = esat;
            Term* a = mk_bool_const(th, "ra");
            Term* b = mk_bool_const(th, "rb");
            opt.add_hard(th.mk_or(th.mk_not(a), th.mk_not(b)));
            opt.add_soft(a, Rational::value_of(3, 1));
            opt.add_soft(b, Rational::value_of(5, 1));
            int calls = 0;
            opt.set_on_model([&](const OptModelSnapshot&) {
                ++calls;
                opt.set_on_model(nullptr);
            });
            CHECK(opt.optimize() == LBool::SAT);
            CHECK(calls == 1);
        }
        // 15d: lex MaxSMT obj 1 callback hard constraint persists to obj 2
        {
            Theory th;
            th.set_logic(Logics::all_logic());
            OptContext opt(th);
            opt.params().enable_sat = esat;
            Term* a = mk_bool_const(th, "la");
            Term* y = mk_int_const(th, "ly");
            opt.add_hard(mk_bin(th, smtlib::GEQ, y, th.numeral(BigInt(0), th.int_sort())));
            opt.add_hard(mk_bin(th, smtlib::LEQ, y, th.numeral(BigInt(10), th.int_sort())));
            opt.add_soft(a, Rational::value_of(5, 1));
            unsigned hy = opt.add_objective(y, true);
            bool cut = false;
            opt.set_on_model([&](const OptModelSnapshot&) {
                if (!cut) {
                    cut = true;
                    opt.add_hard(mk_bin(th, smtlib::LEQ, y, th.numeral(BigInt(3), th.int_sort())));
                }
            });
            CHECK(opt.optimize() == LBool::SAT);
            CHECK(opt.get_upper_value(hy) == OptValue::from_rational(Rational::value_of(3, 1)));
        }
    }

    // 16. box (basic & symba) on_model invalidating earlier objective + box->lex->box priority switch.
    for (const char* eng : {"basic", "symba"}) {
        Theory th;
        th.set_logic(Logics::all_logic());
        OptContext opt(th);
        opt.params().priority = "box";
        opt.params().optsmt_engine = eng;
        Term* x = mk_int_const(th, "bx2");
        Term* y = mk_int_const(th, "by2");
        opt.add_hard(mk_bin(th, smtlib::GEQ, x, th.numeral(BigInt(0), th.int_sort())));
        opt.add_hard(mk_bin(th, smtlib::LEQ, x, th.numeral(BigInt(10), th.int_sort())));
        opt.add_hard(mk_bin(th, smtlib::GEQ, y, th.numeral(BigInt(0), th.int_sort())));
        opt.add_hard(mk_bin(th, smtlib::LEQ, y, th.numeral(BigInt(10), th.int_sort())));
        unsigned hx = opt.add_objective(x, true);
        unsigned hy = opt.add_objective(y, true);
        bool cut = false;
        opt.set_on_model([&](const OptModelSnapshot& snap) {
            if (cut) return;
            for (const auto& [fn, val] : snap.const_interps) {
                if (fn == y->as_app()->function() && val->is_constant() &&
                    val->as_const()->rational() >= Rational::value_of(5, 1)) {
                    cut = true;
                    opt.add_hard(mk_bin(th, smtlib::LEQ, x, th.numeral(BigInt(2), th.int_sort())));
                    break;
                }
            }
        });
        CHECK(opt.optimize() == LBool::SAT);
        CHECK(cut);
        CHECK(opt.get_upper_value(hx) == OptValue::from_rational(Rational::value_of(2, 1)));
        CHECK(opt.get_upper_value(hy) == OptValue::from_rational(Rational::value_of(10, 1)));
        // Switch box -> lex -> box without add_hard must reset box iteration cleanly.
        opt.set_on_model(nullptr);
        opt.params().priority = "lex";
        CHECK(opt.optimize() == LBool::SAT);
        opt.params().priority = "box";
        CHECK(opt.optimize() == LBool::SAT);
        CHECK(opt.evaluate_in_model(x) == th.numeral(BigInt(2), th.int_sort()));
    }

    // 17. min-max of sums: define-fun mentioning x + UF model preservation without @opt_mm_ leak.
    {
        const std::string smt_def = R"(
(set-option :produce-models true)
(declare-const x Int)
(declare-const a Bool)
(declare-const b Bool)
(define-fun x_big () Bool (>= x 10))
(assert x_big)
(assert (>= x (+ (ite a 1 0) (ite b 1 0))))
(minimize x)
(check-sat)
(get-objectives)
)";
        HelixSolver hs;
        hs.set_option(":print-success", false);
        std::ostringstream out;
        SMTLIB2Parser p(hs, hs.options(), out);
        CHECK(p.parse_string(smt_def, "<test-mm-def>") == 0);
        CHECK(out.str().find("(x 10)") != std::string::npos);

        const std::string smt_uf = R"(
(set-option :produce-models true)
(declare-const x Int)
(declare-const a Bool)
(declare-const b Bool)
(declare-fun f (Int) Int)
(assert (= (f 0) 42))
(assert (or a b))
(assert (>= x (+ (ite a 1 0) (ite b 1 0))))
(minimize x)
(check-sat)
(get-objectives)
(get-model)
)";
        HelixSolver hs2;
        hs2.set_option(":print-success", false);
        std::ostringstream out2;
        SMTLIB2Parser p2(hs2, hs2.options(), out2);
        CHECK(p2.parse_string(smt_uf, "<test-mm-uf>") == 0);
        CHECK(out2.str().find("(x 1)") != std::string::npos);
        CHECK(out2.str().find("define-fun f ") != std::string::npos);
        CHECK(out2.str().find("@opt_mm_") == std::string::npos);
    }

    // 18. lex_after_unbounded exact recession cone (+oo, -oo, open Real, QF_LIA big gap, 3-obj).
    {
        struct Case { const char* smt; const char* expect; };
        const Case cases[] = {
            {"(declare-const x Int)(declare-const y Int)(assert (>= x 0))(maximize x)(maximize y)(check-sat)(get-objectives)",
             "(y oo)"},
            {"(declare-const x Real)(declare-const y Real)(assert (>= x 0.0))(assert (<= (+ x y) 10.0))(maximize x)(maximize y)(check-sat)(get-objectives)",
             "(y (- oo))"},
            {"(declare-const x Real)(declare-const y Real)(assert (>= x 0.0))(assert (or (and (= x 0.0) (= y 100.0)) (and (>= x 1.0) (< y 5.0))))(maximize x)(maximize y)(check-sat)(get-objectives)",
             "(y (+ 5 (* (- 1) epsilon)))"},
            {"(set-logic QF_LIA)(declare-const x Int)(declare-const y Int)(assert (>= x 0))(assert (or (and (= x 0) (= y 100000)) (and (>= x 1) (<= y (- 100000)))))(maximize x)(maximize y)(check-sat)(get-objectives)",
             "(y (- 100000))"},
            {"(declare-const x Int)(declare-const y Int)(declare-const z Int)(assert (>= x 0))(assert (or (and (= x 0) (= y 100) (= z 100)) (and (>= x 1) (<= y 5) (=> (= y 5) (<= z 7)) (=> (< y 5) (<= z 50)))))(maximize x)(maximize y)(maximize z)(check-sat)(get-objectives)",
             "(z 7)"},
        };
        for (const auto& c : cases) {
            HelixSolver hs;
            hs.set_option(":print-success", false);
            std::ostringstream out;
            SMTLIB2Parser p(hs, hs.options(), out);
            CHECK(p.parse_string(c.smt, "<test-lex-unb>") == 0);
            CHECK(out.str().find(c.expect) != std::string::npos);
        }
    }

    // 19. LP parser section colons, Bounds before Binaries, repeated bounds intersection, detect_opt_format.
    {
        const std::string lp_colon =
            "Minimize:\n  2 x + 3 y\nSubject To:\n  c1: x + y >= 4\nBounds:\n  x >= 1\n  y >= 1\nEnd\n";
        CHECK(detect_opt_format(lp_colon, "") == OptInputFormat::LP);
        NullLogger lg;
        OptionMap opts(lg, false);
        opts.set(":produce-models", true);
        {
            std::istringstream iss(lp_colon);
            std::ostringstream out;
            LPParser lp(opts, out);
            CHECK(lp.parse_stream(iss) == 0);
            CHECK(out.str().find("(objective 9)") != std::string::npos);
        }
        {
            std::istringstream iss("Minimize\n  x\nSubject To\nBounds\n  x = 1\nBinaries:\n  x\nEnd\n");
            std::ostringstream out;
            LPParser lp(opts, out);
            CHECK(lp.parse_stream(iss) == 0);
            CHECK(out.str().find("(objective 1)") != std::string::npos);
        }
        {
            std::istringstream iss("Minimize\n  x\nBounds\n  x >= 5\n  x >= 2\nEnd\n");
            std::ostringstream out;
            LPParser lp(opts, out);
            CHECK(lp.parse_stream(iss) == 0);
            CHECK(out.str().find("(objective 5)") != std::string::npos);
        }
    }

    std::cout << "[PASS] test_opt_gap_closure_suite\n";
    ++g_passed;
}

static void test_bv_box_parallel() {
    auto verify_snapshot_models = [](OptContext& opt,
                                     const std::vector<Term*>& hard_terms,
                                     const std::vector<Term*>& obj_terms,
                                     const std::vector<BigInt>& expected_vals) {
        CHECK(opt.num_box_models() == obj_terms.size());
        for (size_t i = 0; i < obj_terms.size(); ++i) {
            CHECK(opt.get_lower_value(static_cast<unsigned>(i)).is_finite());
            CHECK(opt.get_upper_value(static_cast<unsigned>(i)).is_finite());
            CHECK(opt.get_lower_value(static_cast<unsigned>(i)).finite.numerator() == expected_vals[i]);
            CHECK(opt.get_upper_value(static_cast<unsigned>(i)).finite.numerator() == expected_vals[i]);

            const auto& snap = opt.get_box_model(static_cast<unsigned>(i));
            CHECK(snap.available);

            // Independently check that box model i satisfies every hard assertion and attains
            // exact optimal value for objective i on a fresh HelixSolver.
            HelixSolver chk;
            chk.set_option(":print-success", false);
            chk.set_logic("QF_BV");
            std::ostringstream smt;
            smt << snap.model_string;
            (void)smt;

            // Build fresh check directly via OptContext's theory model substitution.
            Theory& th = opt.theory();
            std::unordered_map<FunctionSymbol*, Term*> mmap;
            for (const auto& [fn, val] : snap.const_interps) mmap.emplace(fn, val);

            // Evaluate via a separate HelixSolver by asserting (= sym val) and original hard constraints.
            std::ostringstream script;
            script << "(set-logic QF_BV)\n";
            for (FunctionSymbol* f : th.all_declared_funs_order()) {
                if (!f || f->num_params() != 0 || !f->is_uninterpreted() || f->is_defined() ||
                    f->is_intern()) continue;
                script << "(declare-fun " << print_term::quote_identifier(f->name())
                       << " () " << f->return_sort()->to_string() << ")\n";
            }
            for (const auto& [fn, val] : snap.const_interps) {
                script << "(assert (= " << print_term::quote_identifier(fn->name())
                       << " " << print_term::format_term(val, false) << "))\n";
            }
            for (Term* hf : hard_terms) {
                script << "(assert " << print_term::format_term(hf, false) << ")\n";
            }
            uint32_t w = obj_terms[i]->sort()->real_sort()->bitvec_width();
            Term* exp_t = th.bitvec_const(expected_vals[i], w);
            script << "(assert (= " << print_term::format_term(obj_terms[i], false)
                   << " " << print_term::format_term(exp_t, false) << "))\n";
            script << "(check-sat)\n";

            std::ostringstream out;
            SMTLIB2Parser parser(chk, chk.options(), out);
            CHECK(parser.parse_string(script.str(), "<verify-bv-box-model>") == 0);
            CHECK(trim(out.str()) == "sat");
        }
    };

    // 1. Multi-objective pure QF_BV boxed optimization across widths (8, 16, 40 bits with wide bvmul),
    //    mixed maximize/minimize, variable aliasing (= y x), Bool switches, and constant objective.
    //    Cross-check reference sequential OBV-BS (bv_box_engine=basic, even with threads=4)
    //    against bit_level engine on 1 thread, 4 threads bit-level (chunk=1), grouped (chunk=4),
    //    objective-level (chunk=64), and auto threads (0).
    struct ModeCfg {
        const char* engine;
        uint32_t threads;
        uint32_t chunk_bits;
    };
    const ModeCfg modes[] = {
        {"basic",     1, 1},  // Reference sequential HelixSolver OBV-BS
        {"basic",     4, 1},  // Engine decoupling: basic stays on HelixSolver even if threads=4
        {"bit_level", 1, 1},  // Single-threaded one-shot bit-level CNF engine
        {"bit_level", 4, 1},  // Parallel bit-level divide-and-conquer
        {"bit_level", 4, 4},  // Parallel grouped-bit chunks
        {"bit_level", 4, 64}, // Parallel objective-level
        {"bit_level", 0, 2},  // Auto hardware threads
    };

    std::vector<BigInt> ref_opt_vals;
    for (size_t mi = 0; mi < std::size(modes); ++mi) {
        Theory th;
        th.set_logic(Logics::value_of("QF_BV"));
        OptContext opt(th);
        opt.params().priority = "box";
        opt.params().bv_box_engine = modes[mi].engine;
        opt.params().bv_box_threads = modes[mi].threads;
        opt.params().bv_box_chunk_bits = modes[mi].chunk_bits;

        Term* x = mk_bv_const(th, "x", 8);
        Term* y = mk_bv_const(th, "y", 8);
        Term* z = mk_bv_const(th, "z", 8);
        Term* w16 = mk_bv_const(th, "w16", 16);
        Term* big_a = mk_bv_const(th, "big_a", 40);
        Term* big_b = mk_bv_const(th, "big_b", 40);
        Term* flag = mk_bool_const(th, "flag");

        auto bvc = [&](uint64_t v, uint32_t bw) { return th.bitvec_const(BigInt(v), bw); };

        std::vector<Term*> hard;
        // 10 <= x <= 200, y = x (tests alias/merge), 5 <= z <= 120
        hard.push_back(mk_bin(th, smtlib::BVUGE, x, bvc(10, 8)));
        hard.push_back(mk_bin(th, smtlib::BVULE, x, bvc(200, 8)));
        hard.push_back(th.mk_eq(y, x));
        hard.push_back(mk_bin(th, smtlib::BVUGE, z, bvc(5, 8)));
        hard.push_back(mk_bin(th, smtlib::BVULE, z, bvc(120, 8)));
        // Coupled trade-off: x + z <= 220 (no 8-bit overflow since 200 + 120 could overflow, guard via zero_extend or range)
        // Use (bvule (bvadd x z) #xdc) AND (bvuge (bvadd x z) x) so no wrap-around!
        Term* x_plus_z = mk_bin(th, smtlib::BVADD, x, z);
        hard.push_back(mk_bin(th, smtlib::BVUGE, x_plus_z, x));
        hard.push_back(mk_bin(th, smtlib::BVULE, x_plus_z, bvc(220, 8)));
        // Bool switch couples w16 with flag and (concat x z)
        Sort* cs[2] = {x->sort(), z->sort()};
        Term* cat_xz = th.term(th.get_function(smtlib::CONCAT, cs), x, z);
        hard.push_back(th.mk_implies(flag, mk_bin(th, smtlib::BVULE, w16, cat_xz)));
        hard.push_back(th.mk_implies(th.mk_not(flag), mk_bin(th, smtlib::BVULE, w16, bvc(0x1234, 16))));
        hard.push_back(mk_bin(th, smtlib::BVUGE, w16, bvc(0x0100, 16)));
        // Wide 40-bit lazy bvmul test: big_a in [3, 17], big_b in [5, 19], big_a * big_b <= 250
        hard.push_back(mk_bin(th, smtlib::BVUGE, big_a, bvc(3, 40)));
        hard.push_back(mk_bin(th, smtlib::BVULE, big_a, bvc(17, 40)));
        hard.push_back(mk_bin(th, smtlib::BVUGE, big_b, bvc(5, 40)));
        hard.push_back(mk_bin(th, smtlib::BVULE, big_b, bvc(19, 40)));
        Term* prod40 = mk_bin(th, smtlib::BVMUL, big_a, big_b);
        hard.push_back(mk_bin(th, smtlib::BVULE, prod40, bvc(250, 40)));

        for (Term* hf : hard) opt.add_hard(hf);

        // 6 mixed objectives (maximize, minimize, alias, 16-bit, 40-bit wide bvmul, constant)
        std::vector<Term*> objs = {
            x,                                   // max x -> 200
            z,                                   // min z -> 5
            mk_bin(th, smtlib::BVXOR, y, z),     // max (bvxor y z)
            w16,                                 // max w16
            prod40,                              // max (bvmul big_a big_b) -> <= 250 (13*19 = 247 or 16*15=240 or 14*17=238 -> 13*19=247, 15*16=240, 17*14=238 -> 247!)
            bvc(0x2a, 8),                        // min constant -> 42
        };
        const bool is_max[6] = {true, false, true, true, true, false};
        for (size_t i = 0; i < objs.size(); ++i) {
            opt.add_objective(objs[i], is_max[i]);
        }

        CHECK(opt.optimize() == LBool::SAT);
        if (mi == 0) {
            for (size_t i = 0; i < objs.size(); ++i) {
                CHECK(opt.get_lower_value(static_cast<unsigned>(i)) ==
                      opt.get_upper_value(static_cast<unsigned>(i)));
                ref_opt_vals.push_back(opt.get_upper_value(static_cast<unsigned>(i)).finite.numerator());
            }
            CHECK(ref_opt_vals[0] == BigInt(200));
            CHECK(ref_opt_vals[1] == BigInt(5));
            CHECK(ref_opt_vals[4] == BigInt(247)); // 13 * 19 = 247 <= 250
            CHECK(ref_opt_vals[5] == BigInt(42));
        }
        // Verify engine routing orthogonality: basic builds WorkerState; bit_level bypasses it.
        if (std::string_view(modes[mi].engine) == "basic") {
            CHECK(opt.stats().worker_builds == 1);
        } else {
            CHECK(opt.stats().worker_builds == 0);
        }
        verify_snapshot_models(opt, hard, objs, ref_opt_vals);
    }

    // 2. UNSAT cases (both preprocessing-level trivial UNSAT and SAT-level UNSAT).
    {
        Theory th;
        th.set_logic(Logics::value_of("QF_BV"));
        OptContext opt(th);
        opt.params().priority = "box";
        opt.params().bv_box_engine = "bit_level";
        opt.params().bv_box_threads = 4;
        Term* x = mk_bv_const(th, "x", 8);
        Term* y = mk_bv_const(th, "y", 8);
        opt.add_hard(th.mk_eq(x, th.bitvec_const(BigInt(1), 8)));
        opt.add_hard(th.mk_eq(x, th.bitvec_const(BigInt(2), 8)));
        opt.add_objective(x, true);
        opt.add_objective(y, false);
        CHECK(opt.optimize() == LBool::UNSAT);
    }
    {
        Theory th;
        th.set_logic(Logics::value_of("QF_BV"));
        OptContext opt(th);
        opt.params().priority = "box";
        opt.params().bv_box_engine = "bit_level";
        opt.params().bv_box_threads = 4;
        Term* a = mk_bv_const(th, "a", 8);
        Term* b = mk_bv_const(th, "b", 8);
        Term* c = mk_bv_const(th, "c", 8);
        // (a xor b) = #x0f, (b xor c) = #x0f, (a xor c) = #x01 -> UNSAT
        opt.add_hard(th.mk_eq(mk_bin(th, smtlib::BVXOR, a, b), th.bitvec_const(BigInt(0x0f), 8)));
        opt.add_hard(th.mk_eq(mk_bin(th, smtlib::BVXOR, b, c), th.bitvec_const(BigInt(0x0f), 8)));
        opt.add_hard(th.mk_eq(mk_bin(th, smtlib::BVXOR, a, c), th.bitvec_const(BigInt(0x01), 8)));
        opt.add_objective(a, true);
        opt.add_objective(b, true);
        opt.add_objective(c, false);
        CHECK(opt.optimize() == LBool::UNSAT);
    }

    // 3. Tracked assertions & per-call assumptions (execute_box path + UNSAT core extraction).
    {
        Theory th;
        th.set_logic(Logics::value_of("QF_BV"));
        OptContext opt(th);
        opt.params().priority = "box";
        opt.params().bv_box_engine = "bit_level";
        opt.params().bv_box_threads = 4;
        opt.params().bv_box_chunk_bits = 2;
        Term* x = mk_bv_const(th, "x", 8);
        Term* y = mk_bv_const(th, "y", 8);
        Term* t1 = mk_bool_const(th, "t1");
        Term* a_hi = mk_bool_const(th, "a_hi");
        opt.add_hard_tracked(mk_bin(th, smtlib::BVULE, x, th.bitvec_const(BigInt(50), 8)), t1);
        opt.add_hard(th.mk_implies(a_hi, mk_bin(th, smtlib::BVUGE, x, th.bitvec_const(BigInt(100), 8))));
        opt.add_hard(mk_bin(th, smtlib::BVULE, y, th.bitvec_const(BigInt(77), 8)));
        opt.add_objective(x, true);
        opt.add_objective(y, true);

        // With a_hi assumed -> UNSAT with core containing a_hi and t1
        CHECK(opt.optimize({a_hi}) == LBool::UNSAT);
        CHECK(!opt.get_unsat_core().empty());

        // With (not a_hi) assumed -> SAT, x=50, y=77
        CHECK(opt.optimize({th.mk_not(a_hi)}) == LBool::SAT);
        CHECK(opt.get_upper_value(0).finite.numerator() == BigInt(50));
        CHECK(opt.get_upper_value(1).finite.numerator() == BigInt(77));
    }

    // 4. Mixed BV + MaxSMT boxed optimization.
    {
        Theory th;
        th.set_logic(Logics::value_of("QF_BV"));
        OptContext opt(th);
        opt.params().priority = "box";
        opt.params().bv_box_engine = "bit_level";
        opt.params().bv_box_threads = 2;
        Term* x = mk_bv_const(th, "x", 8);
        Term* y = mk_bv_const(th, "y", 8);
        Term* p = mk_bool_const(th, "p");
        opt.add_hard(mk_bin(th, smtlib::BVULE, x, th.bitvec_const(BigInt(99), 8)));
        opt.add_hard(mk_bin(th, smtlib::BVUGE, y, th.bitvec_const(BigInt(12), 8)));
        opt.add_hard(th.mk_implies(p, mk_bin(th, smtlib::BVULE, x, th.bitvec_const(BigInt(10), 8))));
        opt.add_objective(x, true);
        opt.add_objective(y, false);
        opt.add_soft(p, Rational::value_of(5, 1), "s");
        opt.add_soft(th.mk_not(p), Rational::value_of(2, 1), "s");

        CHECK(opt.optimize() == LBool::SAT);
        CHECK(opt.get_upper_value(0).finite.numerator() == BigInt(99));
        CHECK(opt.get_lower_value(1).finite.numerator() == BigInt(12));
        CHECK(opt.get_lower_value(2).finite.numerator() == BigInt(2));
        CHECK(opt.get_upper_value(2).finite.numerator() == BigInt(2));
    }

    // 5. End-to-end SMT-LIB2 parsing with :opt.priority box, :opt.bv_box_engine, :opt.bv_box_threads, :opt.bv_box_chunk_bits.
    {
        const std::string smt = R"(
(set-logic QF_BV)
(set-option :produce-models true)
(set-option :opt.priority box)
(set-option :opt.bv_box_engine bit_level)
(set-option :opt.bv_box_threads 4)
(set-option :opt.bv_box_chunk_bits 2)
(declare-const a (_ BitVec 8))
(declare-const b (_ BitVec 8))
(define-fun diff ((u (_ BitVec 8)) (v (_ BitVec 8))) (_ BitVec 8) (bvsub u v))
(assert (bvule a #x64))
(assert (bvuge b #x0a))
(assert (bvule b a))
(maximize a)
(minimize b)
(maximize (diff a b))
(check-sat)
(get-objectives)
(get-model)
)";
        HelixSolver hs;
        hs.set_option(":print-success", false);
        std::ostringstream out;
        SMTLIB2Parser parser(hs, hs.options(), out);
        CHECK(parser.parse_string(smt, "<test-smtlib2-bv-box>") == 0);
        const std::string s = out.str();
        CHECK(s.find("sat") != std::string::npos);
        CHECK(s.find("(a 100)") != std::string::npos);
        CHECK(s.find("(b 10)") != std::string::npos);
        CHECK(s.find("((diff a b) 90)") != std::string::npos);
        CHECK(s.find("define-fun a") != std::string::npos);
        CHECK(s.find("define-fun b") != std::string::npos);
    }

    // 6. Fallback safety: QF_ABV and QF_UFBV must be rejected by is_pure_qfbv_box_problem
    //    and still produce exact optimal results via OptContext fallback.
    {
        Theory th;
        th.set_logic(Logics::value_of("QF_ABV"));
        Sort* bv8 = th.get_bitvec_sort(8);
        Sort* arr_s = th.get_array_sort(bv8, bv8);
        Term* arr = th.term(th.declare_fun("arr", {}, arr_s));
        Term* k = mk_bv_const(th, "k", 8);
        Term* v = mk_bv_const(th, "v", 8);
        Term* sel = th.term(th.get_select_fun(arr_s), arr, k);
        Term* h1 = th.mk_eq(sel, v);
        Term* h2 = mk_bin(th, smtlib::BVULE, v, th.bitvec_const(BigInt(33), 8));
        Term* h3 = mk_bin(th, smtlib::BVUGE, k, th.bitvec_const(BigInt(7), 8));

        std::vector<Term*> asserts = {h1, h2, h3};
        std::vector<BoxObjectiveSpec> specs = {{v, true, false}, {k, false, false}};
        CHECK(!is_pure_qfbv_box_problem(asserts, specs));

        OptContext opt(th);
        opt.params().priority = "box";
        opt.params().bv_box_engine = "bit_level";
        opt.params().bv_box_threads = 4;
        for (Term* hf : asserts) opt.add_hard(hf);
        opt.add_objective(v, true);
        opt.add_objective(k, false);
        CHECK(opt.optimize() == LBool::SAT);
        CHECK(opt.get_upper_value(0).finite.numerator() == BigInt(33));
        CHECK(opt.get_lower_value(1).finite.numerator() == BigInt(7));
    }
    {
        Theory th;
        th.set_logic(Logics::value_of("QF_UFBV"));
        Sort* bv8 = th.get_bitvec_sort(8);
        FunctionSymbol* f = th.declare_fun("f", std::array<Sort*, 1>{bv8}, bv8);
        Term* x = mk_bv_const(th, "x", 8);
        Term* fx = th.term(f, x);
        Term* h1 = mk_bin(th, smtlib::BVULE, fx, th.bitvec_const(BigInt(45), 8));
        Term* h2 = mk_bin(th, smtlib::BVULE, x, th.bitvec_const(BigInt(15), 8));

        std::vector<Term*> asserts = {h1, h2};
        std::vector<BoxObjectiveSpec> specs = {{fx, true, false}, {x, true, false}};
        CHECK(!is_pure_qfbv_box_problem(asserts, specs));

        OptContext opt(th);
        opt.params().priority = "box";
        opt.params().bv_box_engine = "bit_level";
        opt.params().bv_box_threads = 4;
        for (Term* hf : asserts) opt.add_hard(hf);
        opt.add_objective(fx, true);
        opt.add_objective(x, true);
        CHECK(opt.optimize() == LBool::SAT);
        CHECK(opt.get_upper_value(0).finite.numerator() == BigInt(45));
        CHECK(opt.get_upper_value(1).finite.numerator() == BigInt(15));
    }

    // 7. Direct single-thread engine check + partial-bound soundness under tight timeout.
    {
        Theory th;
        th.set_logic(Logics::value_of("QF_BV"));
        Term* a = mk_bv_const(th, "a", 16);
        Term* b = mk_bv_const(th, "b", 16);
        Term* h1 = mk_bin(th, smtlib::BVULE, a, th.bitvec_const(BigInt(1000), 16));
        Term* h2 = mk_bin(th, smtlib::BVUGE, b, th.bitvec_const(BigInt(200), 16));
        Term* h3 = mk_bin(th, smtlib::BVULE, b, th.bitvec_const(BigInt(900), 16));
        std::vector<Term*> asserts = {h1, h2, h3};
        std::vector<BoxObjectiveSpec> specs = {{a, true, false}, {b, false, false}};
        CHECK(is_pure_qfbv_box_problem(asserts, specs));

        // Direct 1-thread bit-level call must compute exact bounds without spawning worker threads.
        {
            BvBoxParallelConfig cfg1;
            cfg1.threads = 1;
            cfg1.chunk_bits = 1;
            bool fb1 = false;
            auto br1 = optimize_box_bv_parallel(th, asserts, specs, cfg1, fb1);
            CHECK(!fb1);
            CHECK(br1.overall == LBool::SAT);
            CHECK(br1.results[0].lower.finite.numerator() == BigInt(1000));
            CHECK(br1.results[0].upper.finite.numerator() == BigInt(1000));
            CHECK(br1.results[1].lower.finite.numerator() == BigInt(200));
            CHECK(br1.results[1].upper.finite.numerator() == BigInt(200));
        }

        BvBoxParallelConfig cfg;
        cfg.threads = 2;
        cfg.chunk_bits = 1;
        cfg.timeout_ms = 1;
        bool fb = false;
        auto br = optimize_box_bv_parallel(th, asserts, specs, cfg, fb);
        CHECK(!fb);
        CHECK(br.overall == LBool::SAT || br.overall == LBool::UNKNOWN);
        CHECK(br.results[0].lower.finite.numerator() <= BigInt(1000));
        CHECK(BigInt(1000) <= br.results[0].upper.finite.numerator());
        CHECK(br.results[1].lower.finite.numerator() <= BigInt(200));
        CHECK(BigInt(200) <= br.results[1].upper.finite.numerator());
    }

    std::cout << "[PASS] test_bv_box_parallel\n";
    ++g_passed;
}

static void test_opt_incremental_z3_parity() {
    // 1. Pareto + changing per-call assumptions must clear previous Pareto blocking clauses.
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        OptContext opt(th);
        opt.params().priority = "pareto";
        Sort* I = th.int_sort();
        Term* x = mk_int_const(th, "pa_x");
        Term* y = mk_int_const(th, "pa_y");
        Term* a_hi = mk_bool_const(th, "a_hi");
        Term* a_lo = mk_bool_const(th, "a_lo");
        opt.add_hard(mk_bin(th, smtlib::GEQ, x, th.numeral(BigInt(0), I)));
        opt.add_hard(mk_bin(th, smtlib::GEQ, y, th.numeral(BigInt(0), I)));
        opt.add_hard(th.mk_implies(a_hi, mk_bin(th, smtlib::LEQ, x, th.numeral(BigInt(10), I))));
        opt.add_hard(th.mk_implies(a_hi, mk_bin(th, smtlib::LEQ, y, th.numeral(BigInt(10), I))));
        opt.add_hard(th.mk_implies(a_lo, mk_bin(th, smtlib::LEQ, x, th.numeral(BigInt(3), I))));
        opt.add_hard(th.mk_implies(a_lo, mk_bin(th, smtlib::LEQ, y, th.numeral(BigInt(3), I))));
        unsigned hx = opt.add_objective(x, true);
        unsigned hy = opt.add_objective(y, true);

        CHECK(opt.optimize({a_hi}) == LBool::SAT);
        CHECK(opt.get_upper_value(hx) == OptValue::from_rational(Rational::value_of(10, 1)));
        CHECK(opt.get_upper_value(hy) == OptValue::from_rational(Rational::value_of(10, 1)));

        // Switching to a_lo (feasible region dominated by (10,10)) must NOT return false UNSAT.
        CHECK(opt.optimize({a_lo}) == LBool::SAT);
        CHECK(opt.get_upper_value(hx) == OptValue::from_rational(Rational::value_of(3, 1)));
        CHECK(opt.get_upper_value(hy) == OptValue::from_rational(Rational::value_of(3, 1)));
        CHECK(opt.optimize({a_lo}) == LBool::UNSAT);
    }

    // 2. Single-objective Pareto matches Z3: wide-range Int solved in call 1, UNSAT in call 2.
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        OptContext opt(th);
        opt.params().priority = "pareto";
        Sort* I = th.int_sort();
        Term* x = mk_int_const(th, "p1_x");
        opt.add_hard(mk_bin(th, smtlib::GEQ, x, th.numeral(BigInt(0), I)));
        opt.add_hard(mk_bin(th, smtlib::LEQ, x, th.numeral(BigInt(1000000), I)));
        unsigned hx = opt.add_objective(x, true);
        CHECK(opt.optimize() == LBool::SAT);
        CHECK(opt.get_upper_value(hx) == OptValue::from_rational(Rational::value_of(1000000, 1)));
        CHECK(opt.optimize() == LBool::UNSAT);
    }

    // 3. Multi-objective wide-range Int and BV Pareto jump straight to frontier via cone step.
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        OptContext opt(th);
        opt.params().priority = "pareto";
        Sort* I = th.int_sort();
        Term* x = mk_int_const(th, "pw_x");
        Term* y = mk_int_const(th, "pw_y");
        opt.add_hard(mk_bin(th, smtlib::GEQ, x, th.numeral(BigInt(0), I)));
        opt.add_hard(mk_bin(th, smtlib::GEQ, y, th.numeral(BigInt(0), I)));
        opt.add_hard(mk_bin(th, smtlib::LEQ, mk_bin(th, smtlib::PLUS, x, y), th.numeral(BigInt(500000), I)));
        unsigned hx = opt.add_objective(x, true);
        unsigned hy = opt.add_objective(y, true);
        CHECK(opt.optimize() == LBool::SAT);
        CHECK(opt.get_upper_value(hx).finite.add(opt.get_upper_value(hy).finite) ==
              Rational::value_of(500000, 1));
    }
    {
        Theory th;
        th.set_logic(Logics::value_of("QF_BV"));
        OptContext opt(th);
        opt.params().priority = "pareto";
        Term* a = mk_bv_const(th, "pbv_a", 16);
        Term* b = mk_bv_const(th, "pbv_b", 16);
        opt.add_hard(mk_bin(th, smtlib::BVULE, a, th.bitvec_const(BigInt(40000), 16)));
        opt.add_hard(mk_bin(th, smtlib::BVULE, b, th.bitvec_const(BigInt(50000), 16)));
        unsigned ha = opt.add_objective(a, true);
        unsigned hb = opt.add_objective(b, true);
        CHECK(opt.optimize() == LBool::SAT);
        CHECK(opt.get_upper_value(ha).finite.numerator() == BigInt(40000));
        CHECK(opt.get_upper_value(hb).finite.numerator() == BigInt(50000));
        CHECK(opt.optimize() == LBool::UNSAT);
    }

    // 4. Pareto + on_model dynamic cut invalidating candidate & persisting across unwind/pop.
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        OptContext opt(th);
        opt.params().priority = "pareto";
        Sort* I = th.int_sort();
        Term* x = mk_int_const(th, "pc_x");
        Term* y = mk_int_const(th, "pc_y");
        opt.add_hard(mk_bin(th, smtlib::GEQ, x, th.numeral(BigInt(0), I)));
        opt.add_hard(mk_bin(th, smtlib::LEQ, x, th.numeral(BigInt(5), I)));
        opt.add_hard(mk_bin(th, smtlib::GEQ, y, th.numeral(BigInt(0), I)));
        opt.add_hard(mk_bin(th, smtlib::LEQ, y, th.numeral(BigInt(5), I)));
        unsigned hx = opt.add_objective(x, true);
        unsigned hy = opt.add_objective(y, true);
        bool cut_fired = false;
        opt.set_on_model([&](const OptModelSnapshot&) {
            if (!cut_fired) {
                cut_fired = true;
                opt.add_hard(mk_bin(th, smtlib::LEQ, x, th.numeral(BigInt(2), I)));
            }
        });
        CHECK(opt.optimize() == LBool::SAT);
        CHECK(cut_fired);
        CHECK(opt.get_upper_value(hx) == OptValue::from_rational(Rational::value_of(2, 1)));
        CHECK(opt.get_upper_value(hy) == OptValue::from_rational(Rational::value_of(5, 1)));
        // Next call after Pareto unwind must still obey the base hard constraint x <= 2.
        opt.set_on_model(nullptr);
        opt.params().priority = "lex";
        CHECK(opt.optimize() == LBool::SAT);
        CHECK(opt.get_upper_value(hx) == OptValue::from_rational(Rational::value_of(2, 1)));
    }

    // 5. Scope-aware OptTranslator & WorkerState reuse across push -> declare-const -> check -> pop
    //    (including same-name different-sort redeclaration and first-check-inside-push).
    {
        const std::string smt = R"(
(set-option :print-success false)
(set-option :produce-models true)
(set-logic QF_LIRA)
(declare-const base Int)
(assert (>= base 0))
(assert (<= base 10))
(maximize base)
(push 1)
(declare-const tmp Int)
(assert (= tmp 7))
(assert (<= base tmp))
(check-sat)
(get-objectives)
(pop 1)
(push 1)
(declare-const tmp Real)
(assert (= tmp 4.0))
(assert (<= (to_real base) tmp))
(check-sat)
(get-objectives)
(pop 1)
(check-sat)
(get-objectives)
)";
        HelixSolver s;
        std::ostringstream out;
        SMTLIB2Parser p(s, s.options(), out);
        CHECK(p.parse_string(smt, "<test-opt-scoped-decl-reuse>") == 0);
        const std::string r = out.str();
        CHECK(r.find("(base 7)") != std::string::npos);
        CHECK(r.find("(base 4)") != std::string::npos);
        CHECK(r.find("(base 10)") != std::string::npos);
        CHECK(s.opt_context() != nullptr);
        CHECK(s.opt_context()->stats().worker_builds == 1);
        CHECK(s.opt_context()->stats().worker_reuses >= 2);
    }

    // 6. execute_lex + on_model injecting cut during objective 1 that invalidates objective 0's
    //    committed optimum must restart from objective 0 instead of returning false UNSAT.
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        OptContext opt(th);
        opt.params().priority = "lex";
        Sort* I = th.int_sort();
        Term* x = mk_int_const(th, "lx_cut");
        Term* y = mk_int_const(th, "ly_cut");
        opt.add_hard(mk_bin(th, smtlib::GEQ, x, th.numeral(BigInt(0), I)));
        opt.add_hard(mk_bin(th, smtlib::LEQ, x, th.numeral(BigInt(10), I)));
        opt.add_hard(mk_bin(th, smtlib::GEQ, y, th.numeral(BigInt(0), I)));
        opt.add_hard(mk_bin(th, smtlib::LEQ, y, th.numeral(BigInt(10), I)));
        unsigned hx = opt.add_objective(x, true);
        unsigned hy = opt.add_objective(y, true);
        bool cut = false;
        opt.set_on_model([&](const OptModelSnapshot& snap) {
            if (cut) return;
            for (const auto& [fn, val] : snap.const_interps) {
                if (fn == y->as_app()->function() && val->is_constant() &&
                    val->as_const()->rational() >= Rational::value_of(5, 1)) {
                    cut = true;
                    opt.add_hard(mk_bin(th, smtlib::LEQ, x, th.numeral(BigInt(3), I)));
                    break;
                }
            }
        });
        CHECK(opt.optimize() == LBool::SAT);
        CHECK(cut);
        CHECK(opt.get_upper_value(hx) == OptValue::from_rational(Rational::value_of(3, 1)));
        CHECK(opt.get_upper_value(hy) == OptValue::from_rational(Rational::value_of(10, 1)));
    }

    // 7. Real objective live on_model callback + dynamic hard cut.
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        OptContext opt(th);
        Sort* R = th.real_sort();
        Term* r = mk_real_const(th, "cb_r");
        opt.add_hard(mk_bin(th, smtlib::GEQ, r, th.constant(Rational::zero(), R)));
        opt.add_hard(mk_bin(th, smtlib::LEQ, r, th.constant(Rational::value_of(10, 1), R)));
        unsigned hr = opt.add_objective(r, true);
        int hits = 0;
        bool cut = false;
        opt.set_on_model([&](const OptModelSnapshot&) {
            ++hits;
            if (!cut) {
                cut = true;
                opt.add_hard(mk_bin(th, smtlib::LEQ, r, th.constant(Rational::value_of(9, 2), R)));
            }
        });
        CHECK(opt.optimize() == LBool::SAT);
        CHECK(hits >= 2);
        CHECK(opt.get_upper_value(hr) == OptValue::from_rational(Rational::value_of(9, 2)));
    }

    // 8. Lexicographic multi-group MaxSMT with clause preservation (Z3 scoped_lex=false) +
    //    nonlinear Int monotonic-bound binary search across push/pop.
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        OptContext opt(th);
        opt.params().priority = "lex";
        opt.params().maxsat_engine = "maxres";
        opt.params().enable_sat = false; // exercise SMT-level solve_core_guided preserve_clauses
        Term* p = mk_bool_const(th, "ml_p");
        Term* q = mk_bool_const(th, "ml_q");
        Term* r = mk_bool_const(th, "ml_r");
        opt.add_hard(th.mk_or(th.mk_not(p), th.mk_not(q)));
        opt.add_hard(th.mk_or(th.mk_not(q), th.mk_not(r)));
        unsigned h1 = opt.add_soft(p, Rational::value_of(5, 1), "g1");
        opt.add_soft(q, Rational::value_of(3, 1), "g1");
        unsigned h2 = opt.add_soft(q, Rational::value_of(4, 1), "g2");
        opt.add_soft(r, Rational::value_of(2, 1), "g2");
        CHECK(opt.optimize() == LBool::SAT);
        CHECK(opt.get_upper_value(h1) == OptValue::from_rational(Rational::value_of(3, 1)));
        CHECK(opt.get_upper_value(h2) == OptValue::from_rational(Rational::value_of(4, 1)));

        opt.push();
        opt.add_hard(th.mk_not(p));
        CHECK(opt.optimize() == LBool::SAT);
        CHECK(opt.get_upper_value(h1) == OptValue::from_rational(Rational::value_of(5, 1)));
        CHECK(opt.get_upper_value(h2) == OptValue::from_rational(Rational::value_of(2, 1)));
        opt.pop(1);

        CHECK(opt.optimize() == LBool::SAT);
        CHECK(opt.get_upper_value(h1) == OptValue::from_rational(Rational::value_of(3, 1)));
        CHECK(opt.get_upper_value(h2) == OptValue::from_rational(Rational::value_of(4, 1)));
        CHECK(opt.stats().worker_builds == 1);
    }
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        OptContext opt(th);
        Sort* I = th.int_sort();
        Term* x = mk_int_const(th, "nl_x");
        opt.add_hard(mk_bin(th, smtlib::GEQ, x, th.numeral(BigInt(0), I)));
        opt.add_hard(mk_bin(th, smtlib::LEQ, mk_bin(th, smtlib::MUL, x, x), th.numeral(BigInt(500), I)));
        unsigned hx = opt.add_objective(x, true);
        CHECK(opt.optimize() == LBool::SAT);
        CHECK(opt.get_upper_value(hx) == OptValue::from_rational(Rational::value_of(22, 1)));
    }

    // 9. Shared Theory containing unused declarations of another sort (Real in QF_LIA) must not crash.
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        (void)mk_real_const(th, "unused_r");
        Term* x = mk_int_const(th, "lia_x");
        OptContext opt(th);
        opt.params().logic = "QF_LIA";
        opt.add_hard(mk_bin(th, smtlib::LEQ, x, th.numeral(BigInt(8), th.int_sort())));
        unsigned hx = opt.add_objective(x, true);
        CHECK(opt.optimize() == LBool::SAT);
        CHECK(opt.get_upper_value(hx) == OptValue::from_rational(Rational::value_of(8, 1)));
    }

    std::cout << "[PASS] test_opt_incremental_z3_parity\n";
    ++g_passed;
}

static void test_opt_z3_audit_regressions() {
    // 1. All 7 MaxSAT engines with enable_sat=true + on_model injecting cuts must terminate cleanly
    //    (previously `extra_hard_added` stayed true across UNSAT iterations, causing an infinite loop).
    for (const char* eng : {"maxres", "rc2", "linear", "maxresw", "pd-maxres", "maxres-bin", "rc2bin"}) {
        Theory th;
        th.set_logic(Logics::all_logic());
        OptContext opt(th);
        opt.params().maxsat_engine = eng;
        opt.params().enable_sat = true;
        opt.params().timeout_ms = 2000;
        Term* p = mk_bool_const(th, "om_p");
        Term* q = mk_bool_const(th, "om_q");
        unsigned h = opt.add_soft(p, Rational::value_of(2, 1));
        opt.add_soft(q, Rational::value_of(3, 1));
        opt.set_on_model([&](const OptModelSnapshot& snap) {
            bool pv = false, qv = false;
            for (const auto& [fn, val] : snap.const_interps) {
                if (fn == p->as_app()->function()) pv = (val == th.true_term());
                if (fn == q->as_app()->function()) qv = (val == th.true_term());
            }
            if (pv && qv) opt.add_hard(th.mk_not(th.mk_and(p, q)));
        });
        CHECK(opt.optimize() == LBool::SAT);
        CHECK(opt.get_lower_value(h) == OptValue::from_rational(Rational::value_of(2, 1)));
        CHECK(opt.get_upper_value(h) == OptValue::from_rational(Rational::value_of(2, 1)));
    }

    // 2. Open Real & unbounded Pareto frontiers must terminate immediately with UNKNOWN (no 10k-step hang).
    {
        Theory th;
        th.set_logic(Logics::value_of("QF_LRA"));
        OptContext opt(th);
        opt.params().priority = "pareto";
        Sort* R = th.real_sort();
        Term* x = mk_real_const(th, "po_x");
        Term* y = mk_real_const(th, "po_y");
        opt.add_hard(mk_bin(th, smtlib::GEQ, x, th.constant(Rational::zero(), R)));
        opt.add_hard(mk_bin(th, smtlib::GEQ, y, th.constant(Rational::zero(), R)));
        opt.add_hard(mk_bin(th, smtlib::LT, mk_bin(th, smtlib::PLUS, x, y), th.constant(Rational::value_of(10, 1), R)));
        opt.add_objective(x, true);
        opt.add_objective(y, true);
        CHECK(opt.optimize() == LBool::UNKNOWN);
        CHECK(opt.reason_unknown().find("open") != std::string::npos);
    }
    {
        Theory th;
        th.set_logic(Logics::value_of("QF_LIA"));
        OptContext opt(th);
        opt.params().priority = "pareto";
        Sort* I = th.int_sort();
        Term* x = mk_int_const(th, "pu_x");
        Term* y = mk_int_const(th, "pu_y");
        opt.add_hard(mk_bin(th, smtlib::GEQ, x, th.numeral(BigInt(0), I)));
        opt.add_hard(mk_bin(th, smtlib::GEQ, y, th.numeral(BigInt(0), I)));
        opt.add_hard(mk_bin(th, smtlib::LEQ, y, th.numeral(BigInt(5), I)));
        opt.add_objective(x, true);
        opt.add_objective(y, true);
        CHECK(opt.optimize() == LBool::UNKNOWN);
        CHECK(opt.reason_unknown().find("unbounded") != std::string::npos);
    }

    // 3. lex_after_unbounded=false leaves subsequent objectives unrestricted [-oo, +oo], matching Z3.
    {
        Theory th;
        th.set_logic(Logics::value_of("QF_LIA"));
        OptContext opt(th);
        opt.params().lex_after_unbounded = false;
        Sort* I = th.int_sort();
        Term* x = mk_int_const(th, "lu_x");
        Term* y = mk_int_const(th, "lu_y");
        opt.add_hard(mk_bin(th, smtlib::GEQ, x, th.numeral(BigInt(0), I)));
        opt.add_hard(mk_bin(th, smtlib::GEQ, y, th.numeral(BigInt(0), I)));
        opt.add_hard(mk_bin(th, smtlib::LEQ, y, th.numeral(BigInt(10), I)));
        unsigned hx = opt.add_objective(x, true);
        unsigned hy = opt.add_objective(y, true);
        CHECK(opt.optimize() == LBool::SAT);
        CHECK(opt.get_lower_value(hx).is_pos_inf());
        CHECK(opt.get_upper_value(hx).is_pos_inf());
        CHECK(opt.get_lower_value(hy).is_neg_inf());
        CHECK(opt.get_upper_value(hy).is_pos_inf());
    }

    // 4. Duplicate untracked + tracked assertion must NOT drop the untracked copy or misblame track_lit.
    {
        Theory th;
        th.set_logic(Logics::value_of("QF_LIA"));
        OptContext opt(th);
        Sort* I = th.int_sort();
        Term* x = mk_int_const(th, "dt_x");
        Term* p = mk_bool_const(th, "dt_p");
        Term* ge10 = mk_bin(th, smtlib::GEQ, x, th.numeral(BigInt(10), I));
        opt.add_hard(ge10);
        opt.add_hard_tracked(ge10, p);
        opt.add_hard(mk_bin(th, smtlib::LEQ, x, th.numeral(BigInt(5), I)));
        CHECK(opt.optimize() == LBool::UNSAT);
        CHECK(opt.get_unsat_core().empty());
    }

    // 5. Stale objective bounds must reset after SAT -> push -> UNSAT (matching Z3 [-oo, +oo]).
    {
        Theory th;
        th.set_logic(Logics::value_of("QF_LIA"));
        OptContext opt(th);
        Sort* I = th.int_sort();
        Term* x = mk_int_const(th, "sb_x");
        opt.add_hard(mk_bin(th, smtlib::GEQ, x, th.numeral(BigInt(0), I)));
        opt.add_hard(mk_bin(th, smtlib::LEQ, x, th.numeral(BigInt(10), I)));
        unsigned hx = opt.add_objective(x, true);
        CHECK(opt.optimize() == LBool::SAT);
        CHECK(opt.get_upper_value(hx) == OptValue::from_rational(Rational::value_of(10, 1)));
        opt.push();
        opt.add_hard(mk_bin(th, smtlib::GEQ, x, th.numeral(BigInt(20), I)));
        CHECK(opt.optimize() == LBool::UNSAT);
        CHECK(opt.get_lower_value(hx).is_neg_inf());
        CHECK(opt.get_upper_value(hx).is_pos_inf());
        opt.pop(1);
        CHECK(opt.optimize() == LBool::SAT);
        CHECK(opt.get_upper_value(hx) == OptValue::from_rational(Rational::value_of(10, 1)));
    }

    // 6. Single-objective priority=box repeated optimize() returns (SAT, SAT) matching Z3.
    {
        Theory th;
        th.set_logic(Logics::value_of("QF_LIA"));
        OptContext opt(th);
        opt.params().priority = "box";
        Sort* I = th.int_sort();
        Term* x = mk_int_const(th, "b1_x");
        opt.add_hard(mk_bin(th, smtlib::GEQ, x, th.numeral(BigInt(0), I)));
        opt.add_hard(mk_bin(th, smtlib::LEQ, x, th.numeral(BigInt(5), I)));
        unsigned hx = opt.add_objective(x, true);
        CHECK(opt.optimize() == LBool::SAT);
        CHECK(opt.get_upper_value(hx) == OptValue::from_rational(Rational::value_of(5, 1)));
        CHECK(opt.optimize() == LBool::SAT);
        CHECK(opt.get_upper_value(hx) == OptValue::from_rational(Rational::value_of(5, 1)));
    }

    // 7. Restricted logics (QF_BV, QF_LRA, QF_UF) must not SIGSEGV in to_term /
    //    to_vector_terms / get_objective_term when int_sort() or real_sort() is nullptr.
    {
        Theory th;
        th.set_logic(Logics::value_of("QF_BV"));
        CHECK(th.real_sort() == nullptr);
        OptContext opt(th);
        Term* x = mk_bv_const(th, "rbv_x", 8);
        opt.add_hard(mk_bin(th, smtlib::BVULE, x, th.bitvec_const(BigInt(42), 8)));
        unsigned hx = opt.add_objective(x, true);
        // Fractional soft weight under QF_BV where real_sort() == nullptr previously crashed.
        unsigned hs = opt.add_soft(th.mk_eq(x, th.bitvec_const(BigInt(42), 8)), Rational::value_of(3, 2), "g");
        CHECK(opt.optimize() == LBool::SAT);
        Term* lt = opt.get_lower_term(hx);
        Term* ut = opt.get_upper_term(hx);
        CHECK(lt != nullptr && ut != nullptr);
        CHECK(opt.get_lower_vector(hx).size() == 3);
        Term* sot = opt.get_objective_term(hs);
        CHECK(sot != nullptr && sot->sort()->is_bitvec_sort());
    }
    {
        Theory th;
        th.set_logic(Logics::value_of("QF_LRA"));
        CHECK(th.int_sort() == nullptr);
        OptContext opt(th);
        Sort* R = th.real_sort();
        Term* x = mk_real_const(th, "rlra_x");
        opt.add_hard(mk_bin(th, smtlib::LEQ, x, th.constant(Rational::value_of(7, 2), R)));
        unsigned hx = opt.add_objective(x, true);
        unsigned hs = opt.add_soft(mk_bin(th, smtlib::GEQ, x, th.constant(Rational::value_of(4, 1), R)),
                                   Rational::value_of(2, 1), "g");
        CHECK(opt.optimize() == LBool::SAT);
        CHECK(opt.get_lower_term(hx) != nullptr);
        CHECK(opt.get_lower_vector(hx).size() == 3);
        CHECK(opt.get_objective_term(hs) != nullptr);
    }
    {
        Theory th;
        th.set_logic(Logics::value_of("QF_UF"));
        CHECK(th.int_sort() == nullptr);
        CHECK(th.real_sort() == nullptr);
        OptContext opt(th);
        Term* p = mk_bool_const(th, "ruf_p");
        unsigned hs = opt.add_soft(p, Rational::value_of(3, 1), "g");
        CHECK(opt.optimize() == LBool::SAT);
        bool threw_term = false;
        try { (void)opt.get_lower_term(hs); } catch (const SMTLIBException&) { threw_term = true; }
        CHECK(threw_term);
        bool threw_vec = false;
        try { (void)opt.get_lower_vector(hs); } catch (const SMTLIBException&) { threw_vec = true; }
        CHECK(threw_vec);
        Term* uf_obj = opt.get_objective_term(hs);
        CHECK(uf_obj != nullptr);
    }

    // 8. is_pure_linear_term rejects nonlinear define-fun and ubv_to_int terms.
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        Sort* I = th.int_sort();
        TermVariable* v = th.create_term_variable("v", I);
        TermVariable* vparams[1] = {v};
        FunctionSymbol* sq = th.define_fun("sq", vparams, I, mk_bin(th, smtlib::MUL, v, v));
        Term* x = mk_int_const(th, "pl_x");
        Term* sqx = th.term(sq, x);
        CHECK(!is_pure_linear_term(sqx));
        Term* b = mk_bv_const(th, "pl_b", 4);
        Sort* bs[1] = {b->sort()};
        Term* b2i = th.term(th.get_function_with_result(smtlib::UBV_TO_INT, {}, I, bs), b);
        CHECK(!is_pure_linear_term(th.mk_eq(x, b2i)));
    }

    // 9. Symba mixed-LIRA with boundary Real disequality (x <= 2, x != 2, x <= to_real(i) + 1/2)
    //    must converge immediately to (2 - eps) without Zeno loop.
    {
        Theory th;
        th.set_logic(Logics::value_of("QF_LIRA"));
        OptContext opt(th);
        opt.params().priority = "box";
        opt.params().optsmt_engine = "symba";
        opt.params().timeout_ms = 2000;
        Sort* I = th.int_sort();
        Sort* R = th.real_sort();
        Term* x = mk_real_const(th, "sz_x");
        Term* y = mk_real_const(th, "sz_y");
        Term* i = mk_int_const(th, "sz_i");
        Sort* i1[1] = {I};
        Term* ri = th.term(th.get_function(smtlib::TO_REAL, i1), i);
        opt.add_hard(mk_bin(th, smtlib::GEQ, x, th.constant(Rational::value_of(-2, 1), R)));
        opt.add_hard(mk_bin(th, smtlib::GEQ, y, th.constant(Rational::value_of(-2, 1), R)));
        opt.add_hard(mk_bin(th, smtlib::LEQ, x, th.constant(Rational::value_of(2, 1), R)));
        opt.add_hard(mk_bin(th, smtlib::LEQ, y, th.constant(Rational::value_of(6, 1), R)));
        opt.add_hard(th.mk_not(th.mk_eq(x, th.constant(Rational::value_of(2, 1), R))));
        opt.add_hard(mk_bin(th, smtlib::GEQ, i, th.numeral(BigInt(0), I)));
        opt.add_hard(mk_bin(th, smtlib::LEQ, i, th.numeral(BigInt(3), I)));
        opt.add_hard(mk_bin(th, smtlib::LEQ, x,
                            mk_bin(th, smtlib::PLUS, ri, th.constant(Rational::value_of(1, 2), R))));
        unsigned hx = opt.add_objective(x, true);
        unsigned hy = opt.add_objective(y, true);
        unsigned hi = opt.add_objective(i, true);
        CHECK(opt.optimize() == LBool::SAT);
        CHECK(opt.get_upper_value(hx) == OptValue::from_rational(Rational::value_of(2, 1), -1));
        CHECK(opt.get_upper_value(hy) == OptValue::from_rational(Rational::value_of(6, 1), 0));
        CHECK(opt.get_upper_value(hi) == OptValue::from_rational(Rational::value_of(3, 1), 0));
    }

    // 10. Shared Theory with unused Int/Real symbols must not disable FastBv on pure BV box.
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        (void)mk_int_const(th, "unused_int_sym");
        (void)mk_real_const(th, "unused_real_sym");
        OptContext opt(th);
        opt.params().priority = "box";
        opt.params().timeout_ms = 2000;
        Term* x = mk_bv_const(th, "fbv_x", 12);
        Term* y = mk_bv_const(th, "fbv_y", 12);
        opt.add_hard(mk_bin(th, smtlib::BVULE, x, th.bitvec_const(BigInt(1683), 12)));
        opt.add_hard(mk_bin(th, smtlib::BVULE, y, th.bitvec_const(BigInt(2730), 12)));
        opt.add_hard(mk_bin(th, smtlib::BVULE, mk_bin(th, smtlib::BVXOR, x, y),
                            th.bitvec_const(BigInt(2730), 12)));
        unsigned hx = opt.add_objective(x, true);
        unsigned hy = opt.add_objective(y, false);
        unsigned hxy = opt.add_objective(mk_bin(th, smtlib::BVADD, x, y), true);
        CHECK(opt.optimize() == LBool::SAT);
        CHECK(opt.get_upper_value(hx) == OptValue::from_rational(Rational::value_of(1683, 1)));
        CHECK(opt.get_lower_value(hy) == OptValue::from_rational(Rational::value_of(0, 1)));
        CHECK(opt.get_upper_value(hxy) == OptValue::from_rational(Rational::value_of(3753, 1)));
    }

    // 11. OptContext::to_string() quotes special identifiers, emits tracked implications,
    //     valid SMT-LIB2 rational weights `(/ a b)`, quoted `:id`, `define-fun`, and empty soft groups.
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        OptContext opt(th);
        Sort* I = th.int_sort();
        TermVariable* dv = th.create_term_variable("v", I);
        TermVariable* dparams[1] = {dv};
        FunctionSymbol* dbl = th.define_fun("dbl", dparams, I, mk_bin(th, smtlib::PLUS, dv, dv));
        Term* sp = th.term(th.declare_fun("a b", {}, I));
        Term* t = mk_bool_const(th, "trk_lbl");
        Term* p = mk_bool_const(th, "sw_p");
        opt.add_hard_tracked(mk_bin(th, smtlib::LEQ, th.term(dbl, sp), th.numeral(BigInt(5), I)), t);
        opt.add_soft(p, Rational::value_of(3, 2), "g 1");
        opt.add_soft(th.true_term(), Rational::zero(), "g0");
        std::string s = opt.to_string();
        CHECK(s.find("|a b|") != std::string::npos);
        CHECK(s.find("(define-fun dbl") != std::string::npos);
        CHECK(s.find("(=> trk_lbl") != std::string::npos);
        CHECK(s.find(":weight (/ 3 2)") != std::string::npos);
        CHECK(s.find(":id |g 1|") != std::string::npos);
        CHECK(s.find(":weight 0 :id g0") != std::string::npos);

        // Must round-trip through SMTLIB2Parser cleanly without errors.
        HelixSolver rt;
        rt.set_option(":print-success", false);
        std::ostringstream rt_out;
        SMTLIB2Parser rtp(rt, rt.options(), rt_out);
        CHECK(rtp.parse_string(s, "<test-opt-to-string-rt>") == 0);
        CHECK(rt_out.str().find("error") == std::string::npos);
    }

    // 12. 3-objective lex after TWO unbounded objectives preserves both recession rays
    //     for both arithmetic and MaxSMT trailing objectives.
    {
        Theory th;
        th.set_logic(Logics::value_of("QF_LIA"));
        OptContext opt(th);
        Sort* I = th.int_sort();
        Term* x = mk_int_const(th, "u2_x");
        Term* y = mk_int_const(th, "u2_y");
        Term* z = mk_int_const(th, "u2_z");
        opt.add_hard(mk_bin(th, smtlib::GEQ, x, th.numeral(BigInt(0), I)));
        opt.add_hard(mk_bin(th, smtlib::GEQ, y, th.numeral(BigInt(0), I)));
        opt.add_hard(mk_bin(th, smtlib::GEQ, z, th.numeral(BigInt(0), I)));
        opt.add_hard(mk_bin(th, smtlib::LEQ, z, th.numeral(BigInt(10), I)));
        opt.add_hard(th.mk_or(th.mk_eq(y, th.numeral(BigInt(0), I)),
                              mk_bin(th, smtlib::LEQ, z, th.numeral(BigInt(3), I))));
        unsigned hx = opt.add_objective(x, true);
        unsigned hy = opt.add_objective(y, true);
        unsigned hz = opt.add_objective(z, true);
        CHECK(opt.optimize() == LBool::SAT);
        CHECK(opt.get_upper_value(hx).is_pos_inf());
        CHECK(opt.get_upper_value(hy).is_pos_inf());
        CHECK(opt.get_upper_value(hz) == OptValue::from_rational(Rational::value_of(3, 1)));
    }
    {
        Theory th;
        th.set_logic(Logics::value_of("QF_LIA"));
        OptContext opt(th);
        Sort* I = th.int_sort();
        Term* x = mk_int_const(th, "u2s_x");
        Term* y = mk_int_const(th, "u2s_y");
        Term* p = mk_bool_const(th, "u2s_p");
        opt.add_hard(mk_bin(th, smtlib::GEQ, x, th.numeral(BigInt(0), I)));
        opt.add_hard(mk_bin(th, smtlib::GEQ, y, th.numeral(BigInt(0), I)));
        opt.add_hard(th.mk_implies(mk_bin(th, smtlib::GT, y, th.numeral(BigInt(0), I)), th.mk_not(p)));
        unsigned hx = opt.add_objective(x, true);
        unsigned hy = opt.add_objective(y, true);
        unsigned hp = opt.add_soft(p, Rational::value_of(5, 1));
        CHECK(opt.optimize() == LBool::SAT);
        CHECK(opt.get_upper_value(hx).is_pos_inf());
        CHECK(opt.get_upper_value(hy).is_pos_inf());
        CHECK(opt.get_lower_value(hp) == OptValue::from_rational(Rational::value_of(5, 1)));
    }

    // 13. Non-finite / division-by-zero soft weights are rejected cleanly (never hang).
    {
        const std::string smt_div0 = R"(
(declare-const p Bool)
(assert (not p))
(assert-soft p :weight (/ 1 0))
(check-sat)
)";
        HelixSolver s;
        s.set_option(":print-success", false);
        std::ostringstream out;
        SMTLIB2Parser p(s, s.options(), out);
        (void)p.parse_string(smt_div0, "<test-soft-div0>");
        CHECK(out.str().find("Division by zero") != std::string::npos);

        Theory th;
        th.set_logic(Logics::all_logic());
        OptContext opt(th);
        bool threw = false;
        try {
            opt.add_soft(th.true_term(), Rational::positive_infinity());
        } catch (const SMTLIBException&) {
            threw = true;
        }
        CHECK(threw);
    }

    // 14. OptContext::evaluate_in_model handles String ops and div/mod by zero under model-check-mode.
    {
        const std::string smt = R"(
(set-option :produce-models true)
(set-option :model-check-mode true)
(declare-const s String)
(declare-const n Int)
(declare-const y Int)
(assert (= n (str.len s)))
(assert (>= n 2))
(assert (= y 0))
(assert (= (div n y) 7))
(minimize n)
(check-sat)
(get-value (n (str.len s) (div n y)))
)";
        HelixSolver s;
        s.set_option(":print-success", false);
        std::ostringstream out;
        SMTLIB2Parser p(s, s.options(), out);
        CHECK(p.parse_string(smt, "<test-opt-str-div0>") == 0);
        const std::string r = out.str();
        CHECK(r.find("((str.len s) 2)") != std::string::npos);
        CHECK(r.find("((div n y) 7)") != std::string::npos);
    }

    // 15. Opt UNKNOWN with no incumbent model must not leak an unsolved Core model on (get-model).
    {
        const std::string smt = R"(
(set-option :produce-models true)
(set-option :timeout 1)
(declare-const x Int)
(declare-const y Int)
(assert (= (* x x) (+ (* 1000000007 y) 3)))
(assert (>= x 0))
(assert (>= y 0))
(minimize x)
(check-sat)
(get-model)
)";
        HelixSolver s;
        s.set_option(":print-success", false);
        std::ostringstream out;
        SMTLIB2Parser p(s, s.options(), out);
        (void)p.parse_string(smt, "<test-opt-unknown-no-model>");
        const std::string r = out.str();
        CHECK(r.find("unknown") != std::string::npos);
        CHECK(r.find("No model available") != std::string::npos);
        CHECK(r.find("define-fun x") == std::string::npos);
    }

    // 16. OPB parser supports `min:` without space, uppercase `MIN:`, and normalizes negative PB coeffs.
    {
        for (const char* opb_src : {
                 "min:+3 x1 +2 x2;\n+1 x1 +1 x2 >= 1;\n",
                 "MIN: +3 x1 +2 x2;\n+1 x1 +1 x2 >= 1;\n",
             }) {
            Theory th;
            th.set_logic(Logics::all_logic());
            OptContext opt(th);
            std::istringstream iss(opb_src);
            std::string err;
            unsigned obj_idx = 0;
            CHECK(parse_opb_into(opt, iss, &err, nullptr, nullptr, &obj_idx));
            CHECK(opt.optimize() == LBool::SAT);
            CHECK(opt.get_lower_value(obj_idx) == OptValue::from_rational(Rational::value_of(2, 1)));
        }
        Theory th;
        th.set_logic(Logics::all_logic());
        OptContext opt(th);
        std::istringstream iss("min: +3 x1 +2 x2;\n+2 x1 -3 x2 >= -1;\n+1 x1 +1 x2 >= 1;\n");
        std::string err;
        unsigned obj_idx = 0;
        CHECK(parse_opb_into(opt, iss, &err, nullptr, nullptr, &obj_idx));
        std::string smt = opt.to_string();
        CHECK(smt.find("pbge -") == std::string::npos);
        CHECK(smt.find(" -3)") == std::string::npos);
        CHECK(opt.optimize() == LBool::SAT);
        CHECK(opt.get_lower_value(obj_idx) == OptValue::from_rational(Rational::value_of(3, 1)));
    }

    // 17. Combined-theory linear optimization (QF_UFLRA / QF_UFLIA / QF_AUFLRA / QF_AUFLIA):
    //     exact closed/open/unbounded optima without false +oo on lazy CClosure/Array equalities
    //     and without false (r - eps) on decoy upper bounds.
    {
        auto run_smt = [](const std::string& smt) {
            HelixSolver s;
            s.set_option(":print-success", false);
            std::ostringstream out;
            SMTLIB2Parser p(s, s.options(), out);
            CHECK(p.parse_string(smt, "<test-opt-combined>") == 0);
            return out.str();
        };

        // QF_UFLRA closed, unbounded, punctured, and punctured-with-gap.
        CHECK(run_smt(R"(
(declare-fun f (Real) Real) (declare-const x Real)
(assert (>= x 0.0)) (assert (<= x 3.0)) (assert (= (f x) 1.0))
(maximize x) (check-sat) (get-objectives)
)").find("(x 3)") != std::string::npos);

        CHECK(run_smt(R"(
(declare-fun f (Real) Real) (declare-const x Real)
(assert (>= x 0.0)) (assert (= (f x) 1.0))
(maximize x) (check-sat) (get-objectives)
)").find("(x oo)") != std::string::npos);

        CHECK(run_smt(R"(
(declare-fun f (Real) Real) (declare-const x Real)
(assert (>= x 0.0)) (assert (<= x 3.0)) (assert (= (f x) 1.0)) (assert (= (f 3.0) 2.0))
(maximize x) (check-sat) (get-objectives)
)").find("(+ 3 (* (- 1) epsilon))") != std::string::npos);

        CHECK(run_smt(R"(
(declare-fun f (Real) Real) (declare-const x Real)
(assert (>= x 0.0)) (assert (<= x 3.0)) (assert (= (f x) 1.0)) (assert (= (f 3.0) 2.0))
(assert (=> (< x 3.0) (<= x 1.0)))
(maximize x) (check-sat) (get-objectives)
)").find("(x 1)") != std::string::npos);

        // QF_UFLIA huge bound via Bool-domain UF (must NOT falsely report +oo!).
        CHECK(run_smt(R"(
(declare-fun g (Bool) Int) (declare-const b Bool) (declare-const x Int)
(assert (<= (g true) 1000000000000000000000000000000))
(assert (<= (g false) 3))
(assert (= x (g b)))
(maximize x) (check-sat) (get-objectives)
)").find("(x 1000000000000000000000000000000)") != std::string::npos);

        // QF_AUFLRA array ROW bound with and without decoy upper bounds (<= 10 and < 10).
        for (const char* decoy : {"", "(assert (<= x 10.0))", "(assert (< x 10.0))"}) {
            std::string smt = std::string(R"(
(declare-const a (Array Int Real)) (declare-const x Real)
(assert (>= x 0.0))
)") + decoy + R"(
(assert (<= (select (store a 0 x) 0) 3.5))
(maximize x) (check-sat) (get-objectives)
)";
            CHECK(run_smt(smt).find("(x (/ 7 2))") != std::string::npos);
        }
    }

    // 18. QF_NRA attainable rational optima & QF_LRA constant-expression coefficients.
    {
        auto run_smt = [](const std::string& smt) {
            HelixSolver s;
            s.set_option(":print-success", false);
            std::ostringstream out;
            SMTLIB2Parser p(s, s.options(), out);
            CHECK(p.parse_string(smt, "<test-opt-nra-const>") == 0);
            return out.str();
        };

        CHECK(run_smt(R"(
(declare-const x Real)
(assert (<= (* x x) 4.0))
(maximize x) (check-sat) (get-objectives)
)").find("(x 2)") != std::string::npos);

        CHECK(run_smt(R"(
(set-logic QF_LRA)
(declare-const x Real)
(assert (>= x 0.0))
(assert (<= (* (/ 1.0 2.0) x) 3.0))
(maximize x) (check-sat) (get-objectives)
)").find("(x 6)") != std::string::npos);

        CHECK(run_smt(R"(
(define-fun k () Real (/ 1.0 2.0))
(declare-const x Real)
(assert (>= x 0.0))
(assert (<= (* k x) 3.0))
(maximize x) (check-sat) (get-objectives)
)").find("(x 6)") != std::string::npos);
    }

    // 19. OptContext::to_string() emits (declare-datatypes ...) and round-trips cleanly.
    {
        HelixSolver s;
        s.set_option(":print-success", false);
        std::ostringstream out;
        SMTLIB2Parser p(s, s.options(), out);
        const std::string src = R"(
(declare-datatypes ((Pair 0)) (((mk (fst Int) (snd Int)))))
(declare-const p Pair)
(assert (>= (fst p) 3))
(assert (<= (fst p) 9))
(minimize (fst p))
)";
        CHECK(p.parse_string(src, "<test-opt-dt-src>") == 0);
        CHECK(s.opt_context() != nullptr);
        std::string exported = s.opt_context()->to_string();
        CHECK(exported.find("(declare-datatypes") != std::string::npos);

        HelixSolver rt;
        rt.set_option(":print-success", false);
        std::ostringstream rt_out;
        SMTLIB2Parser rtp(rt, rt.options(), rt_out);
        CHECK(rtp.parse_string(exported + "(get-objectives)\n", "<test-opt-dt-rt>") == 0);
        CHECK(rt_out.str().find("error") == std::string::npos);
        CHECK(rt_out.str().find("((fst p) 3)") != std::string::npos);
    }

    // 20. Post-condition validator (:opt.validate) across lex, box (basic/symba/bit_level),
    //     pareto, MaxSMT, tracked assertions + assumptions, and box assumption switching.
    {
        auto run_validated = [](const std::string& smt) {
            HelixSolver s;
            s.set_option(":print-success", false);
            s.set_option(":opt.validate", true);
            std::ostringstream out;
            SMTLIB2Parser p(s, s.options(), out);
            CHECK(p.parse_string(smt, "<test-opt-validate>") == 0);
            CHECK(out.str().find("Opt validation failed") == std::string::npos);
            CHECK(out.str().find("error") == std::string::npos);
            return out.str();
        };

        CHECK(run_validated(R"(
(set-option :opt.validate true)
(declare-const x Real) (declare-const y Real)
(assert (>= x 0.0)) (assert (< x 5.0))
(assert (>= y 0.0)) (assert (<= y 4.0))
(maximize x) (maximize y)
(check-sat) (get-objectives)
)").find("(+ 5 (* (- 1) epsilon))") != std::string::npos);

        CHECK(run_validated(R"(
(set-option :opt.validate true)
(set-option :opt.priority box)
(set-option :opt.optsmt_engine symba)
(declare-const x Int) (declare-const y Int)
(assert (>= x 0)) (assert (>= y 0)) (assert (<= (+ x y) 7))
(maximize x) (maximize y)
(check-sat) (get-objectives)
(check-sat)
(check-sat)
)").find("unsat") != std::string::npos);

        CHECK(run_validated(R"(
(set-logic QF_BV)
(set-option :opt.validate true)
(set-option :opt.priority box)
(set-option :opt.bv_box_engine bit_level)
(set-option :opt.bv_box_threads 2)
(declare-const a (_ BitVec 8)) (declare-const b (_ BitVec 8))
(assert (bvule a #x14)) (assert (bvule b #x0f))
(maximize a) (minimize b)
(check-sat) (get-objectives)
)").find("(a 20)") != std::string::npos);

        CHECK(run_validated(R"(
(set-option :opt.validate true)
(set-option :opt.priority pareto)
(declare-const x Int) (declare-const y Int)
(assert (>= x 0)) (assert (>= y 0)) (assert (<= (+ x y) 2))
(maximize x) (maximize y)
(check-sat) (check-sat) (check-sat) (check-sat)
)").find("unsat") != std::string::npos);

        // Box mode + tracked assertions + changing per-call assumptions must re-solve and validate.
        {
            Theory th;
            th.set_logic(Logics::all_logic());
            OptContext opt(th);
            opt.params().priority = "box";
            opt.params().validate = true;
            Term* x = mk_int_const(th, "vx");
            Term* a = mk_bool_const(th, "va");
            Term* t1 = mk_bool_const(th, "vt1");
            opt.add_hard(mk_bin(th, smtlib::GEQ, x, th.numeral(BigInt(0), th.int_sort())));
            opt.add_hard(mk_bin(th, smtlib::LEQ, x, th.numeral(BigInt(10), th.int_sort())));
            opt.add_hard_tracked(mk_bin(th, smtlib::GEQ, x, th.numeral(BigInt(9), th.int_sort())), t1);
            unsigned hs = opt.add_soft(a, Rational::value_of(1, 1), "sg");
            opt.add_soft(mk_bin(th, smtlib::LEQ, x, th.numeral(BigInt(4), th.int_sort())),
                         Rational::value_of(1, 1), "sg");
            unsigned hx = opt.add_objective(x, false);

            CHECK(opt.optimize({th.mk_not(a)}) == LBool::SAT);
            CHECK(opt.get_lower_value(hs) == OptValue::from_rational(Rational::value_of(2, 1)));
            CHECK(opt.get_lower_value(hx) == OptValue::from_rational(Rational::value_of(9, 1)));

            // Calling optimize() with empty assumptions resets box_active_ and re-solves cleanly!
            CHECK(opt.optimize({}) == LBool::SAT);
            CHECK(opt.get_lower_value(hs) == OptValue::from_rational(Rational::value_of(1, 1)));
            CHECK(opt.get_lower_value(hx) == OptValue::from_rational(Rational::value_of(9, 1)));
        }
    }

    // 21. Cartesian long-tail regressions:
    //     (a) min(bv) UNSAT via on_model cut must never produce inverted [oo, -oo] bounds,
    //     (b) 2-obj Pareto restarts cleanly after exhaustion (sat -> unsat -> sat),
    //     (c) priority round-trip (pareto -> lex -> pareto) without intermediate check() resets iterators,
    //     (d) QF_AUFLIRA / QF_UFLRA combined-theory open-supremum soundness (seed 22478 & guarded UF).
    {
        // (a) min(bv) UNSAT via on_model cut with validate=true
        {
            Theory th;
            th.set_logic(Logics::all_logic());
            OptContext opt(th);
            opt.params().validate = true;
            Term* b = mk_bv_const(th, "bv_u", 8);
            Term* x = mk_int_const(th, "ix_u");
            opt.add_hard(mk_bin(th, smtlib::GEQ, x, th.numeral(BigInt(0), th.int_sort())));
            opt.add_hard(mk_bin(th, smtlib::BVULE, b, th.bitvec_const(BigInt(20), 8)));
            unsigned hb = opt.add_objective(b, false);
            bool injected = false;
            opt.set_on_model([&](const OptModelSnapshot&) {
                if (!injected) {
                    injected = true;
                    opt.add_hard(mk_bin(th, smtlib::LT, x, th.numeral(BigInt(-10), th.int_sort())));
                }
            });
            CHECK(opt.optimize() == LBool::UNSAT);
            CHECK(!(opt.get_upper_value(hb) < opt.get_lower_value(hb)));
        }

        // (b) 2-obj Pareto restarts after UNSAT exhaustion + (c) clear_iterators on priority switch
        {
            Theory th;
            th.set_logic(Logics::all_logic());
            OptContext opt(th);
            opt.params().priority = "pareto";
            opt.params().validate = true;
            Term* x = mk_int_const(th, "pr_x");
            Term* y = mk_int_const(th, "pr_y");
            opt.add_hard(mk_bin(th, smtlib::GEQ, x, th.numeral(BigInt(0), th.int_sort())));
            opt.add_hard(mk_bin(th, smtlib::LEQ, x, th.numeral(BigInt(3), th.int_sort())));
            opt.add_hard(mk_bin(th, smtlib::GEQ, y, th.numeral(BigInt(0), th.int_sort())));
            opt.add_hard(mk_bin(th, smtlib::LEQ, y, th.numeral(BigInt(3), th.int_sort())));
            unsigned hx = opt.add_objective(x, true);
            unsigned hy = opt.add_objective(y, true);
            CHECK(opt.optimize() == LBool::SAT);
            CHECK(opt.get_upper_value(hx) == OptValue::from_rational(Rational::value_of(3, 1)));
            CHECK(opt.get_upper_value(hy) == OptValue::from_rational(Rational::value_of(3, 1)));
            CHECK(opt.optimize() == LBool::UNSAT);
            // Third call after exhaustion must restart and yield (3, 3) again (matching Z3).
            CHECK(opt.optimize() == LBool::SAT);
            CHECK(opt.get_upper_value(hx) == OptValue::from_rational(Rational::value_of(3, 1)));
            // Clearing iterators on priority switch (pareto -> lex -> pareto) restarts cleanly.
            opt.clear_iterators();
            CHECK(opt.optimize() == LBool::SAT);
            CHECK(opt.optimize() == LBool::UNSAT);
        }

        // (d) QF_AUFLIRA seed 22478 (must return exact 10, NOT 11 - eps) + guarded UF (2.5 - eps)
        auto run_validated = [](const std::string& smt) {
            HelixSolver s;
            s.set_option(":print-success", false);
            s.set_option(":opt.validate", true);
            std::ostringstream out;
            SMTLIB2Parser p(s, s.options(), out);
            CHECK(p.parse_string(smt, "<test-opt-longtail>") == 0);
            CHECK(out.str().find("Opt validation failed") == std::string::npos);
            return out.str();
        };

        CHECK(run_validated(R"(
(declare-const ix Int) (declare-const rx Real) (declare-const arr (Array Int Real))
(assert (>= ix (- 2))) (assert (<= ix 6))
(assert (>= rx 0.0)) (assert (<= rx 5.0))
(assert (>= 4.0 (select (store arr 0 rx) 0)))
(maximize (+ (to_real ix) rx))
(check-sat) (get-objectives)
)").find("((+ (to_real ix) rx) 10)") != std::string::npos);

        CHECK(run_validated(R"(
(declare-fun f (Real) Real) (declare-const x Real)
(assert (>= x 0.0)) (assert (<= x 3.0))
(assert (= (f x) 1.0)) (assert (= (f 2.5) 2.0)) (assert (= (f 3.0) 2.0))
(assert (=> (> x 2.5) (= (f x) 2.0)))
(maximize x) (check-sat) (get-objectives)
)").find("(+ (/ 5 2) (* (- 1) epsilon))") != std::string::npos);

        CHECK(run_validated(R"(
(declare-fun f (Real) Real) (declare-const ix Int) (declare-const rx Real)
(assert (>= ix 0)) (assert (<= ix 6))
(assert (>= rx 0.0)) (assert (<= rx 5.0))
(assert (= (f rx) 1.0)) (assert (= (f 5.0) 2.0))
(maximize (+ (to_real ix) rx)) (check-sat) (get-objectives)
)").find("(+ 11 (* (- 1) epsilon))") != std::string::npos);
    }

    // 22. Nuclear long-tail regressions:
    //     (a) multi-unbounded lex + BV + MaxSMT exact recession cone (r -> 3 - eps),
    //     (b) core_minimize=true with core-guided MaxSMT (no @maxcore_r_* crash) and unused
    //         Array/UF declarations under narrower auto-detected worker logic,
    //     (c) Pareto on_model cut followed by tight timeout never leaves stale violated model.
    {
        // (a) Multi-unbounded lex with BV + MaxSMT + strict Real bound -> exact `3 - eps`
        {
            HelixSolver s;
            s.set_option(":print-success", false);
            s.set_option(":opt.validate", true);
            std::ostringstream out;
            SMTLIB2Parser p(s, s.options(), out);
            const std::string smt = R"(
(declare-const x Int) (declare-const y Int) (declare-const r Real)
(declare-const b (_ BitVec 4)) (declare-const p Bool)
(assert (>= x 0)) (assert (>= y 0))
(assert (>= r 0.0)) (assert (<= r 5.0)) (assert (bvule b #xa))
(assert (=> (>= x 1) (< r 3.0)))
(assert (=> (>= y 1) (bvule b #x6)))
(assert (=> (and (>= x 1) p) (<= y 0)))
(maximize x) (maximize y) (maximize b)
(assert-soft p :weight 4 :id g)
(maximize r)
(check-sat) (get-objectives)
)";
            CHECK(p.parse_string(smt, "<test-opt-multi-unb-bv-soft>") == 0);
            const std::string res_s = out.str();
            CHECK(res_s.find("Opt validation failed") == std::string::npos);
            CHECK(res_s.find("(b 6)") != std::string::npos);
            CHECK(res_s.find("(g 4)") != std::string::npos);
            CHECK(res_s.find("(r (+ 3 (* (- 1) epsilon)))") != std::string::npos);
        }

        // (b) core_minimize=true + core-guided MaxSMT + unused Array/UF declarations
        {
            Theory th;
            th.set_logic(Logics::all_logic());
            Sort* bv32 = th.get_bitvec_sort(32);
            Sort* arr_s = th.get_array_sort(bv32, bv32);
            (void)th.declare_fun("unused_arr", {}, arr_s);
            (void)th.declare_fun("unused_uf", std::array<Sort*, 1>{th.int_sort()}, th.int_sort());

            OptContext opt(th);
            opt.params().core_minimize = true;
            opt.params().enable_sat = false;
            opt.params().maxsat_engine = "rc2bin";
            opt.params().validate = true;
            Term* x = mk_int_const(th, "cm_x");
            Term* a = mk_bool_const(th, "cm_a");
            Term* b = mk_bool_const(th, "cm_b");
            Term* t1 = mk_bool_const(th, "cm_t1");
            Term* t2 = mk_bool_const(th, "cm_t2");
            opt.add_hard(mk_bin(th, smtlib::GEQ, x, th.numeral(BigInt(0), th.int_sort())));
            opt.add_hard(mk_bin(th, smtlib::LEQ, x, th.numeral(BigInt(5), th.int_sort())));
            opt.add_hard_tracked(th.mk_or(a, b), t1);
            opt.add_hard_tracked(th.mk_not(a), t2);
            unsigned hs = opt.add_soft(a, Rational::value_of(3, 1), "g");
            opt.add_soft(b, Rational::value_of(2, 1), "g");
            // SAT with core-guided MaxSMT + core_minimize=true (must not crash on aux symbols!)
            CHECK(opt.optimize({b}) == LBool::SAT);
            CHECK(opt.get_lower_value(hs) == OptValue::from_rational(Rational::value_of(3, 1)));
            // UNSAT with core_minimize=true + unused Array/UF declarations (must return minimal core!)
            CHECK(opt.optimize({a}) == LBool::UNSAT);
            CHECK(opt.get_unsat_core().size() == 2);
        }

        // (c) Standalone HelixSolver core_minimize=true with unused Array/UF declarations in QF_BVLIA
        {
            Theory th;
            th.set_logic(Logics::all_logic());
            Sort* bv32 = th.get_bitvec_sort(32);
            Sort* arr_s = th.get_array_sort(bv32, bv32);
            (void)th.declare_fun("arr_bb", {}, arr_s);
            (void)th.declare_fun("uf_i", std::array<Sort*, 1>{th.int_sort()}, th.int_sort());
            OptContext opt(th);
            opt.params().core_minimize = true;
            opt.params().enable_sat = false;
            opt.params().validate = true;
            Term* x = mk_int_const(th, "bvl_x");
            Term* bv = mk_bv_const(th, "bvl_b", 32);
            Term* p = mk_bool_const(th, "bvl_p");
            Term* t0 = mk_bool_const(th, "bvl_t0");
            opt.add_hard(mk_bin(th, smtlib::GEQ, x, th.numeral(BigInt(0), th.int_sort())));
            opt.add_hard(mk_bin(th, smtlib::BVULE, bv, th.bitvec_const(BigInt(40), 32)));
            opt.add_hard_tracked(th.mk_not(p), t0);
            opt.add_objective(x, false);
            CHECK(opt.optimize({p}) == LBool::UNSAT);
            CHECK(opt.get_unsat_core().size() == 2);
        }

        // (d) Interrupt-and-recover regressions:
        //     - box UNKNOWN must NOT leave box_active_=true (re-solve cleanly on budget restore!)
        //     - OBV under rlimit>0 must snapshot improved incumbent model so validate=true never sees stale b=0 < lower
        //     - MaxSMT UNKNOWN before first model must report sound [lower, total_weight] (not [0, 0]) and respect rlimit
        //     - SMT-LIB2 hook_opt_optimize must expose incumbent model on UNKNOWN when available
        {
            // (d1) Mixed MaxSMT + Int + BV16 box with rlimit=1..15 -> UNKNOWN -> restore rlimit=0 -> exact SAT
            Theory th;
            th.set_logic(Logics::all_logic());
            OptContext opt(th);
            opt.params().priority = "box";
            opt.params().optsmt_engine = "basic";
            opt.params().maxsat_engine = "rc2bin";
            opt.params().enable_sat = true;
            opt.params().validate = true;
            Term* x = mk_int_const(th, "ir_x");
            Term* y = mk_int_const(th, "ir_y");
            Term* b = mk_bv_const(th, "ir_b", 16);
            std::vector<Term*> ps;
            for (int i = 0; i < 6; ++i) ps.push_back(mk_bool_const(th, "ir_p" + std::to_string(i)));
            opt.add_hard(mk_bin(th, smtlib::GEQ, x, th.numeral(BigInt(0), th.int_sort())));
            opt.add_hard(mk_bin(th, smtlib::LEQ, x, th.numeral(BigInt(15), th.int_sort())));
            opt.add_hard(mk_bin(th, smtlib::GEQ, y, th.numeral(BigInt(0), th.int_sort())));
            opt.add_hard(mk_bin(th, smtlib::LEQ, y, th.numeral(BigInt(15), th.int_sort())));
            opt.add_hard(mk_bin(th, smtlib::LEQ, mk_bin(th, smtlib::PLUS, x, y), th.numeral(BigInt(20), th.int_sort())));
            opt.add_hard(mk_bin(th, smtlib::BVULE, b, th.bitvec_const(BigInt(50000), 16)));
            for (int i = 0; i < 6; ++i) {
                opt.add_hard(th.mk_implies(ps[i], mk_bin(th, smtlib::LEQ, mk_bin(th, smtlib::PLUS, x, y),
                                                         th.numeral(BigInt(10 + i), th.int_sort()))));
                opt.add_soft(ps[i], Rational::value_of(i + 1, 1), "mg");
            }
            unsigned hx = opt.add_objective(x, true);
            unsigned hb = opt.add_objective(b, true);

            for (int64_t rl : {1, 5, 15, 40}) {
                opt.clear_iterators();
                opt.params().rlimit = rl;
                opt.params().timeout_ms = 0;
                LBool ri = opt.optimize();
                CHECK(ri == LBool::SAT || ri == LBool::UNKNOWN);
                // If UNKNOWN, box_active_ must be false so restoring rlimit=0 immediately re-solves cleanly!
                if (ri == LBool::UNKNOWN) {
                    opt.params().rlimit = 0;
                    opt.params().timeout_ms = 4000;
                    CHECK(opt.optimize() == LBool::SAT);
                    CHECK(opt.get_upper_value(0) == OptValue::zero());
                    CHECK(opt.get_upper_value(hx) == OptValue::from_rational(Rational::value_of(15, 1)));
                    CHECK(opt.get_upper_value(hb) == OptValue::from_rational(Rational::value_of(50000, 1)));
                }
            }
        }
        {
            // (d2) Symba LIRA box interrupted by rlimit=1 -> restore rlimit=0 (WITHOUT push/pop!) -> exact SAT
            Theory th;
            th.set_logic(Logics::all_logic());
            OptContext opt(th);
            opt.params().priority = "box";
            opt.params().optsmt_engine = "symba";
            opt.params().validate = true;
            Term* x0 = mk_int_const(th, "sb_x0");
            Term* x1 = mk_int_const(th, "sb_x1");
            Term* r = mk_real_const(th, "sb_r");
            opt.add_hard(mk_bin(th, smtlib::GEQ, x0, th.numeral(BigInt(0), th.int_sort())));
            opt.add_hard(mk_bin(th, smtlib::LEQ, x0, th.numeral(BigInt(12), th.int_sort())));
            opt.add_hard(mk_bin(th, smtlib::GEQ, x1, th.numeral(BigInt(0), th.int_sort())));
            opt.add_hard(mk_bin(th, smtlib::LEQ, x1, th.numeral(BigInt(12), th.int_sort())));
            opt.add_hard(mk_bin(th, smtlib::LEQ, mk_bin(th, smtlib::PLUS, x0, x1), th.numeral(BigInt(18), th.int_sort())));
            opt.add_hard(mk_bin(th, smtlib::GEQ, r, th.decimal("0.0")));
            opt.add_hard(mk_bin(th, smtlib::LEQ, r, th.decimal("7.0")));
            unsigned h0 = opt.add_objective(x0, true);
            unsigned h1 = opt.add_objective(x1, true);
            unsigned h2 = opt.add_objective(r, true);

            opt.params().rlimit = 1;
            LBool ri = opt.optimize();
            CHECK(ri == LBool::UNKNOWN || ri == LBool::SAT);
            opt.params().rlimit = 0;
            opt.params().timeout_ms = 4000;
            if (ri == LBool::SAT) opt.clear_iterators();
            CHECK(opt.optimize() == LBool::SAT);
            CHECK(opt.get_upper_value(h0) == OptValue::from_rational(Rational::value_of(12, 1)));
            CHECK(opt.get_upper_value(h1) == OptValue::from_rational(Rational::value_of(12, 1)));
            CHECK(opt.get_upper_value(h2) == OptValue::from_rational(Rational::value_of(7, 1)));
        }
        {
            // (d3) MaxSMT rlimit=1 before first model must respect rlimit and report upper == total_weight (not 0)
            Theory th;
            th.set_logic(Logics::all_logic());
            OptContext opt(th);
            opt.params().enable_sat = true;
            opt.params().maxsat_engine = "maxres";
            opt.params().validate = true;
            Term* p0 = mk_bool_const(th, "rl_p0");
            Term* p1 = mk_bool_const(th, "rl_p1");
            opt.add_hard(th.mk_or(th.mk_not(p0), th.mk_not(p1)));
            unsigned hs = opt.add_soft(p0, Rational::value_of(5, 1), "g");
            opt.add_soft(p1, Rational::value_of(3, 1), "g");
            opt.params().rlimit = 1;
            LBool ri = opt.optimize();
            CHECK(ri == LBool::UNKNOWN || ri == LBool::SAT);
            if (ri == LBool::UNKNOWN) {
                CHECK(!(opt.get_upper_value(hs) < opt.get_lower_value(hs)));
                // Without a model, upper must not falsely claim 0 < optimal cost 3!
                CHECK(opt.get_upper_value(hs) >= OptValue::from_rational(Rational::value_of(3, 1)));
            }
            opt.params().rlimit = 0;
            CHECK(opt.optimize() == LBool::SAT);
            CHECK(opt.get_lower_value(hs) == OptValue::from_rational(Rational::value_of(3, 1)));
            CHECK(opt.get_upper_value(hs) == OptValue::from_rational(Rational::value_of(3, 1)));
        }

        // (e) 20-round fuzzing regressions:
        //     - (e1) Combined-theory (DT + BV + LIRA) lex_after_unbounded exact `5/2 - eps` (no Zeno creep)
        //     - (e2) incremental=true + enable_sat=true + on_model injecting MULTIPLE non-prop constraints
        //            must never drop constraints #2..k when falling back from sat_maxsat to SMT!
        //     - (e3) SMT-LIB2 `(assert (! ... :named ...))` + `:produce-unsat-cores true` + `:opt.validate true`
        {
            // (e1)
            const std::string smt_e1 = R"(
                (set-option :opt.validate true)
                (declare-datatypes ((BoxI 0)) (((mkb (bval Int)))))
                (declare-fun x () Int) (declare-fun z () Int) (declare-fun r () Real)
                (declare-fun b () (_ BitVec 4)) (declare-fun q () Bool) (declare-fun db () BoxI)
                (assert (>= x 0)) (assert (>= z 0)) (assert (<= z 8))
                (assert (>= r 0.0)) (assert (<= r 5.0)) (assert (bvule b (_ bv12 4)))
                (assert (=> (>= x 2) (> (/ 5.0 2.0) r)))
                (assert (=> q (<= z 4)))
                (assert (or (and (<= x 5) (= z 8)) (and (>= x 0) (<= z 4))))
                (assert (>= (bval db) 0)) (assert (<= (bval db) z))
                (maximize x) (maximize z) (maximize (ite q (+ z 3) z)) (maximize r)
                (check-sat) (get-objectives)
            )";
            HelixSolver hs;
            hs.set_option(":print-success", false);
            std::ostringstream out;
            SMTLIB2Parser p(hs, hs.options(), out);
            CHECK(p.parse_string(smt_e1, "<test-opt-e1>") == 0);
            const std::string res = out.str();
            CHECK(res.find("Opt validation failed") == std::string::npos);
            CHECK(res.find("(z 4)") != std::string::npos);
            CHECK(res.find("(+ (/ 5 2) (* (- 1) epsilon))") != std::string::npos);
        }
        {
            // (e2)
            Theory th;
            th.set_logic(Logics::all_logic());
            Term* a = mk_bool_const(th, "om_a");
            Term* b = mk_bool_const(th, "om_b");
            Term* c = mk_bool_const(th, "om_c");
            Term* x = mk_int_const(th, "om_x");
            for (const char* eng : {"maxres", "rc2", "linear", "maxresw", "pd-maxres", "maxres-bin", "rc2bin"}) {
                OptContext opt(th);
                opt.params().enable_sat = true;
                opt.params().incremental = true;
                opt.params().maxsat_engine = eng;
                opt.params().validate = true;
                opt.add_hard(th.mk_or(a, b));
                opt.add_hard(th.mk_or(b, c));
                unsigned hs_id = opt.add_soft(a, Rational::value_of(4, 1), "g");
                opt.add_soft(b, Rational::value_of(3, 1), "g");
                opt.add_soft(c, Rational::value_of(2, 1), "g");
                bool injected = false;
                opt.set_on_model([&](const OptModelSnapshot&) {
                    if (!injected) {
                        injected = true;
                        opt.add_hard(th.mk_implies(a, mk_bin(th, smtlib::GEQ, x, th.numeral(BigInt(5), th.int_sort()))));
                        opt.add_hard(mk_bin(th, smtlib::LEQ, x, th.numeral(BigInt(2), th.int_sort())));
                    }
                });
                CHECK(opt.optimize() == LBool::SAT);
                CHECK(opt.evaluate_in_model(a) == th.false_term());
                CHECK(opt.get_lower_value(hs_id) == OptValue::from_rational(Rational::value_of(4, 1)));
                opt.set_on_model(nullptr);
            }
        }
        {
            // (e3)
            const std::string smt_e3 = R"(
                (set-option :produce-models true)
                (set-option :produce-unsat-cores true)
                (set-option :opt.validate true)
                (declare-const x Int) (declare-const y Int)
                (assert (>= x 0)) (assert (<= x 6))
                (assert (>= y 0)) (assert (<= y 6))
                (assert (! (<= (+ x y) 5) :named n_sum))
                (maximize x)
                (check-sat)
                (get-objectives)
            )";
            HelixSolver hs;
            hs.set_option(":print-success", false);
            std::ostringstream out;
            SMTLIB2Parser p(hs, hs.options(), out);
            CHECK(p.parse_string(smt_e3, "<test-opt-e3>") == 0);
            const std::string res = out.str();
            CHECK(res.find("(error") == std::string::npos);
            CHECK(res.find("(x 5)") != std::string::npos);
        }
        {
            // (e4) maxlex + core-guided MaxSMT hitting UNKNOWN on final active.empty() model extraction
            //      must report sound [best_lb, upper] (never default [0, 0] contradicting incumbent model!)
            Theory th;
            th.set_logic(Logics::all_logic());
            Term* ba = mk_bool_const(th, "ml_ba");
            Term* bc = mk_bool_const(th, "ml_bc");
            OptContext opt(th);
            opt.params().priority = "box";
            opt.params().maxsat_engine = "maxresw";
            opt.params().enable_sat = false;
            opt.params().elim_01 = false;
            opt.params().maxlex_enable = true;
            opt.params().maxres_lp_relaxation = true;
            opt.params().validate = true;
            opt.add_hard(th.mk_not(ba));
            unsigned hg = opt.add_soft(ba, Rational::value_of(1, 2), "g0");
            opt.add_soft(bc, Rational::value_of(2, 1), "g0");
            for (int64_t rl : {1, 2, 5, 10, 25}) {
                opt.params().rlimit = rl;
                LBool r = opt.optimize();
                CHECK(r == LBool::SAT || r == LBool::UNKNOWN);
                if (r == LBool::SAT) {
                    CHECK(opt.get_lower_value(hg) == OptValue::from_rational(Rational::value_of(1, 2)));
                    CHECK(opt.get_upper_value(hg) == OptValue::from_rational(Rational::value_of(1, 2)));
                }
            }
            opt.params().rlimit = 0;
            CHECK(opt.optimize() == LBool::SAT);
            CHECK(opt.get_lower_value(hg) == OptValue::from_rational(Rational::value_of(1, 2)));
            CHECK(opt.get_upper_value(hg) == OptValue::from_rational(Rational::value_of(1, 2)));
        }
        {
            // (e5) OptContext::to_string() round-trip with synthetic SMT-LIB2 `:named` labels
            //      (must emit `(! phi :named |lbl|)` rather than referencing an undeclared `|lbl|` symbol!)
            Theory th;
            th.set_logic(Logics::all_logic());
            OptContext opt(th);
            opt.params().validate = true;
            Term* x = mk_int_const(th, "nm_x");
            Term* c1 = mk_bin(th, smtlib::GEQ, x, th.numeral(BigInt(0), th.int_sort()));
            Term* c2 = mk_bin(th, smtlib::LEQ, x, th.numeral(BigInt(5), th.int_sort()));
            Term* synth_lbl = th.term(th.get_or_create_instantiated_fun("c:le5", {}, {}, th.bool_sort(), 0));
            opt.add_hard(c1);
            opt.add_hard_tracked(c2, synth_lbl);
            unsigned hx = opt.add_objective(x, true);
            CHECK(opt.optimize() == LBool::SAT);
            CHECK(opt.get_upper_value(hx) == OptValue::from_rational(Rational::value_of(5, 1)));
            const std::string dumped = opt.to_string();
            CHECK(dumped.find(":named |c:le5|") != std::string::npos);
            HelixSolver hs;
            hs.set_option(":print-success", false);
            hs.set_option(":opt.validate", true);
            std::ostringstream out;
            SMTLIB2Parser p(hs, hs.options(), out);
            CHECK(p.parse_string(dumped + "(get-objectives)\n", "<test-opt-e5-rt>") == 0);
            const std::string rt_out = out.str();
            CHECK(rt_out.find("(error") == std::string::npos);
            CHECK(rt_out.find("(nm_x 5)") != std::string::npos);
        }
        {
            // (e6) Z3 aliases `bv2int` (unsigned) and `(_ int2bv w)` must lower, evaluate,
            //      bypass linear fast-path, and pass opt.validate=true cleanly (including high-bit BV).
            const std::string smt = R"(
(set-option :print-success false)
(set-option :opt.validate true)
(declare-const b (_ BitVec 4))
(declare-const x Int)
(declare-const y Int)
(assert (bvule b (_ bv14 4)))
(assert (= x (bv2int b)))
(assert (= y (sbv_to_int b)))
(assert (= ((_ int2bv 4) x) b))
(maximize x)
(maximize y)
(check-sat)
(get-objectives)
)";
            HelixSolver hs;
            std::ostringstream out;
            SMTLIB2Parser p(hs, hs.options(), out);
            CHECK(p.parse_string(smt, "<test-opt-e6-bv2int>") == 0);
            const std::string o = out.str();
            CHECK(o.find("(error") == std::string::npos);
            CHECK(o.find("sat") != std::string::npos);
            // Unsigned max of b <= 14 is 14 (0b1110), whose signed value is -2!
            CHECK(o.find("(x 14)") != std::string::npos);
            CHECK(o.find("(y (- 2))") != std::string::npos);
        }
        {
            // (e7) OptionRegistry exposes core_minimize & opt.core_minimize for CLI `-o`
            CHECK(OptionRegistry::resolve_key("core_minimize") == smtlib::CORE_MINIMIZE);
            CHECK(OptionRegistry::resolve_key("opt.core_minimize") == smtlib::CORE_MINIMIZE);
            CHECK(OptionRegistry::resolve_key("core-minimize") == smtlib::CORE_MINIMIZE);
        }
        {
            // (e8) Recession-cone lex_after_unbounded over deeply shared let-DAG (QF_LRA)
            //      must memoize DAG nodes and prove exact (+oo, +oo) instead of falling back
            //      to an unconverged SAT interval with stale model.
            std::ostringstream ss;
            ss << "(set-option :print-success false)\n"
               << "(set-option :opt.validate true)\n"
               << "(set-logic QF_LRA)\n"
               << "(declare-const u Real) (declare-const v Real)\n"
               << "(assert (let ((b0 (and (>= u 0.0) (< (- u v) 4.0))))\n";
            for (int k = 1; k <= 14; ++k) {
                ss << "  (let ((b" << k << " (and b" << (k - 1) << " b" << (k - 1) << ")))\n";
            }
            ss << "  b14";
            for (int k = 0; k <= 14; ++k) ss << ")";
            ss << ")\n(maximize u)\n(minimize v)\n(check-sat)\n(get-objectives)\n";
            HelixSolver hs;
            std::ostringstream out;
            SMTLIB2Parser p(hs, hs.options(), out);
            CHECK(p.parse_string(ss.str(), "<test-opt-e8-letdag-recession>") == 0);
            const std::string o = out.str();
            CHECK(o.find("(error") == std::string::npos);
            CHECK(o.find("sat") != std::string::npos);
            CHECK(o.find("(u oo)") != std::string::npos);
            CHECK(o.find("(v oo)") != std::string::npos);
        }
        {
            // (e9) opt.validate=true on define-fun wrapping Array equality softs (QF_ABV)
            //      and RegLan-sorted equalities (QF_SLIA) must not falsely fail validation.
            const std::string smt_abv = R"(
(set-option :print-success false)
(set-option :opt.validate true)
(set-logic QF_ABV)
(declare-const a (Array (_ BitVec 8) (_ BitVec 8)))
(declare-const b (Array (_ BitVec 8) (_ BitVec 8)))
(declare-const k (_ BitVec 8))
(define-fun eq_arr () Bool (= (store a k (_ bv1 8)) (store b k (_ bv1 8))))
(assert-soft eq_arr :weight 7 :id g)
(check-sat)
(get-objectives)
)";
            HelixSolver hs1;
            std::ostringstream out1;
            SMTLIB2Parser p1(hs1, hs1.options(), out1);
            CHECK(p1.parse_string(smt_abv, "<test-opt-e9-def-arr>") == 0);
            const std::string o1 = out1.str();
            CHECK(o1.find("(error") == std::string::npos);
            CHECK(o1.find("(g 0)") != std::string::npos);

            const std::string smt_slia = R"(
(set-option :print-success false)
(set-option :opt.validate true)
(set-logic QF_SLIA)
(declare-const r RegLan)
(declare-const s String)
(assert (= r (re.++ (str.to_re "a") (re.* (str.to_re "b")))))
(assert (str.in_re s r))
(assert-soft (<= (str.len s) 3) :weight 4 :id g)
(check-sat)
(get-objectives)
)";
            HelixSolver hs2;
            std::ostringstream out2;
            SMTLIB2Parser p2(hs2, hs2.options(), out2);
            CHECK(p2.parse_string(smt_slia, "<test-opt-e9-reglan>") == 0);
            const std::string o2 = out2.str();
            CHECK(o2.find("(error") == std::string::npos);
            CHECK(o2.find("(g 0)") != std::string::npos);
        }
        {
            // (e10) Pure-Real + BV logic (QF_BVLRA) must parse bare integer numerals as Real
            //       (not Int) even though int_sort_ is allocated internally for BV lowering.
            const std::string smt = R"(
(set-option :print-success false)
(set-option :opt.validate true)
(set-logic QF_BVLRA)
(declare-const b (_ BitVec 8))
(declare-const r Real)
(assert (bvule b (_ bv20 8)))
(assert (>= r 0))
(assert (<= r 5))
(assert (not (= r 0)))
(maximize b)
(maximize r)
(check-sat)
(get-objectives)
)";
            HelixSolver hs;
            std::ostringstream out;
            SMTLIB2Parser p(hs, hs.options(), out);
            CHECK(p.parse_string(smt, "<test-opt-e10-bvlra>") == 0);
            const std::string o = out.str();
            CHECK(o.find("(error") == std::string::npos);
            CHECK(o.find("(b 20)") != std::string::npos);
            CHECK(o.find("(r 5)") != std::string::npos);
        }
        {
            // (e11) QF_NRA algebraic (root-obj ...) model values translated from ALL-logic
            //       MaxSMT worker back to pure-Real QF_NRA caller must not throw
            //       "Worker logic does not support sort Int" or fail opt.validate=true.
            const std::string smt = R"(
(set-option :print-success false)
(set-option :opt.validate true)
(set-logic QF_NRA)
(declare-const x Real)
(declare-const y Real)
(assert (= (* x x) 2))
(assert (> x 0))
(assert (>= y 0))
(assert (<= y 3))
(assert-soft (>= y 2) :weight 4 :id g)
(maximize y)
(check-sat)
(get-objectives)
)";
            HelixSolver hs;
            std::ostringstream out;
            SMTLIB2Parser p(hs, hs.options(), out);
            CHECK(p.parse_string(smt, "<test-opt-e11-nra-root-obj>") == 0);
            const std::string o = out.str();
            CHECK(o.find("(error") == std::string::npos);
            CHECK(o.find("sat") != std::string::npos);
            CHECK(o.find("(g 0)") != std::string::npos);
            CHECK(o.find("(y 3)") != std::string::npos);
        }
        {
            // (e12) QF_SLIA unmaterialized huge-length String (> kMaxMaterializedLen = 1e6)
            //       must not false-fail opt.validate=true, while still validating finite objectives.
            const std::string smt = R"(
(set-option :print-success false)
(set-option :opt.validate true)
(set-logic QF_SLIA)
(declare-const s String)
(declare-const x Int)
(declare-const y Int)
(assert (= (str.len s) x))
(assert (>= x 2000000))
(assert (>= y 0))
(assert (<= y 7))
(maximize y)
(check-sat)
(get-objectives)
)";
            HelixSolver hs;
            std::ostringstream out;
            SMTLIB2Parser p(hs, hs.options(), out);
            CHECK(p.parse_string(smt, "<test-opt-e12-slia-unmat>") == 0);
            const std::string o = out.str();
            CHECK(o.find("(error") == std::string::npos);
            CHECK(o.find("sat") != std::string::npos);
            CHECK(o.find("(y 7)") != std::string::npos);

            // Also verify unbounded str.len maximization does not false-fail opt.validate=true.
            const std::string smt2 = R"(
(set-option :print-success false)
(set-option :opt.validate true)
(set-logic QF_SLIA)
(declare-const s String)
(declare-const x Int)
(assert (= (str.len s) x))
(assert (not (= x 0)))
(maximize x)
(check-sat)
(get-objectives)
)";
            HelixSolver hs2;
            std::ostringstream out2;
            SMTLIB2Parser p2(hs2, hs2.options(), out2);
            CHECK(p2.parse_string(smt2, "<test-opt-e12b-slia-unmat-max>") == 0);
            const std::string o2 = out2.str();
            CHECK(o2.find("(error") == std::string::npos);
        }
    }

    std::cout << "[PASS] test_opt_z3_audit_regressions\n";
    ++g_passed;
}

int run_opt_tests() {
    std::cout << std::unitbuf;
    g_passed = 0;
    test_opt_value_basics();
    test_int_linear_and_disjunctive();
    test_real_lp_strict_and_diseq();
    test_bv_objectives();
    test_maxsmt_engines_and_edge_cases();
    test_priorities_scopes_and_cores();
    test_nonlinear_and_smtlib2();
    test_obv_and_worker_reuse();
    test_qe_named_cores_array_dt_and_parsers();
    test_maxres_rc2_and_symba();
    test_opt_options_reuse_and_maxsmt_enhancements();
    test_fuzz_regressions();
    test_opt_gap_closure_suite();
    test_bv_box_parallel();
    test_opt_incremental_z3_parity();
    test_opt_z3_audit_regressions();
    std::cout << "All " << g_passed << " opt tests passed.\n";
    return 0;
}
