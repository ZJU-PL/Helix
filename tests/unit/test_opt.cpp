#include "test_helpers.hpp"

#include "logic/print_term.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/theory.hpp"
#include "opt/opt_context.hpp"
#include "opt/opt_value.hpp"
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

    // Pareto continuous Real must return UNKNOWN instead of silently returning a dominated point.
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        OptContext opt(th);
        opt.params().priority = "pareto";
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
    std::cout << "All " << g_passed << " opt tests passed.\n";
    return 0;
}
