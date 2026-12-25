#include "test_helpers.hpp"

#include "logic/print_term.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/theory.hpp"
#include "opt/opt_context.hpp"
#include "opt/opt_parse.hpp"
#include "opt/opt_value.hpp"
#include "option/option_map.hpp"
#include "smtlib2/helix_solver.hpp"
#include "smtlib2/smtlib2_parser.hpp"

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
    std::cout << "All " << g_passed << " opt tests passed.\n";
    return 0;
}
