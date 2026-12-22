#include <helix/helix++.h>

#include <atomic>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <random>
#include <string>
#include <thread>
#include <vector>

namespace {

void check(bool cond, const std::string& msg) {
    if (!cond) {
        std::cerr << "FAIL: " << msg << "\n";
        std::exit(1);
    }
}

void test_mod_bv_and_rem_int() {
    helix::context c;

    // 1. helix::mod and operator% on BitVectors (matching Z3++ bvsmod semantics)
    {
        helix::expr a = c.bv_const("a", 8);
        helix::expr b = c.bv_const("b", 8);
        helix::solver s(c, "QF_BV");
        // Verify mod(a, b) == smod(a, b) == (a % b) across all 8-bit values
        s.add(helix::mod(a, b) != helix::smod(a, b) || (a % b) != helix::smod(a, b));
        check(s.check() == helix::unsat, "BV mod == smod == % universally");

        // Literal overloads on both sides
        helix::solver s2(c, "QF_BV");
        s2.add(a == 0xf9u); // -7 in signed 8-bit
        s2.add(helix::mod(a, 3) != 2u || helix::mod(-7, c.bv_val(3u, 8)) != 2u);
        check(s2.check() == helix::unsat, "BV mod literal overloads (-7 s% 3 == 2)");
        helix::solver s3(c, "QF_BV");
        s3.add(a == 0xfdu); // -3
        s3.add(helix::mod(7, a) != 0xfeu || (7 % a) != 0xfeu); // 7 bvsmod -3 == -2 (0xfe)
        check(s3.check() == helix::unsat, "BV mod left literal overload (7 bvsmod -3 == -2)");
    }

    // 2. helix::rem on Int (matching Z3 4.8.8 exact table!)
    {
        struct Case { int a, b, expected_rem, expected_mod; };
        const Case cases[] = {
            { 7,  3,  1, 1},
            {-7,  3,  2, 2},
            { 7, -3, -1, 1},
            {-7, -3, -2, 2},
            { 6,  3,  0, 0},
            {-6,  3,  0, 0},
            { 6, -3,  0, 0},
            {-6, -3,  0, 0},
        };
        for (const auto& tc : cases) {
            helix::expr x = c.int_const("x");
            helix::expr y = c.int_const("y");
            helix::solver s(c, "QF_LIA");
            s.add(x == tc.a && y == tc.b);
            check(s.check() == helix::sat, "rem/mod case sat");
            helix::model m = s.get_model();
            int got_rem = m.eval(helix::rem(x, y)).get_numeral_int();
            int got_rem_r = m.eval(helix::rem(x, tc.b)).get_numeral_int();
            int got_rem_l = m.eval(helix::rem(tc.a, y)).get_numeral_int();
            int got_mod = m.eval(helix::mod(x, y)).get_numeral_int();
            int got_pct = m.eval(x % y).get_numeral_int();
            check(got_rem == tc.expected_rem && got_rem_r == tc.expected_rem && got_rem_l == tc.expected_rem,
                  "rem(" + std::to_string(tc.a) + "," + std::to_string(tc.b) + ") got " + std::to_string(got_rem));
            check(got_mod == tc.expected_mod && got_pct == tc.expected_mod,
                  "mod(" + std::to_string(tc.a) + "," + std::to_string(tc.b) + ") got " + std::to_string(got_mod));
        }

        // Cross-context translate + snapshot evaluation of rem
        helix::model mm(c);
        helix::expr x = c.int_const("x");
        helix::expr y = c.int_const("y");
        mm.add_const_interp(x.decl(), c.int_val(-7));
        mm.add_const_interp(y.decl(), c.int_val(-3));
        helix::context c2;
        helix::model mm2(mm, c2, helix::model::translate{});
        helix::expr rx = helix::rem(x, y).translate(c2);
        check(mm2.eval(rx).get_numeral_int() == -2, "translated snapshot rem(-7,-3) == -2");

        // Error paths on non-Int
        c.set_enable_exceptions(false);
        helix::expr bx = c.bv_const("bx", 8);
        helix::expr by = c.bv_const("by", 8);
        (void)Helix_mk_rem(c, bx, by);
        check(c.check_error() == HELIX_SORT_ERROR, "rem rejects BV");
        helix::expr rx1 = c.real_const("rx1");
        (void)Helix_mk_rem(c, rx1, x);
        check(c.check_error() == HELIX_SORT_ERROR, "rem rejects Real");
        (void)Helix_mk_rem(c, nullptr, x);
        check(c.check_error() == HELIX_INVALID_ARG, "rem rejects null");
        c.set_enable_exceptions(true);
    }

    std::cout << "[PASS] test_mod_bv_and_rem_int\n";
}

void test_real_numeral_validation() {
    helix::context c;
    // Negative denominator normalized or accepted cleanly
    helix::expr neg_half = c.real_val(1, -2);
    helix::expr expected = c.real_val(-1, 2);
    helix::solver s(c, "QF_LRA");
    s.add(neg_half != expected);
    check(s.check() == helix::unsat, "real_val(1, -2) == real_val(-1, 2)");

    // Zero denominator fractions must be rejected cleanly with HELIX_INVALID_ARG
    c.set_enable_exceptions(false);
    for (const char* bad : {"1/0", "-1/0", "0/0", "42/0"}) {
        (void)Helix_mk_numeral(c, bad, c.real_sort());
        check(c.check_error() == HELIX_INVALID_ARG, std::string("real numeral rejects ") + bad);
    }
    (void)c.real_val(1, 0);
    check(c.check_error() == HELIX_INVALID_ARG, "context::real_val(1, 0) rejects zero denom");
    c.set_enable_exceptions(true);

    bool threw = false;
    try { (void)c.real_val(3, 0); } catch (const helix::exception&) { threw = true; }
    check(threw, "real_val(3, 0) throws in exception mode");

    std::cout << "[PASS] test_real_numeral_validation\n";
}

void test_array_helper() {
    helix::context c;
    helix::array<unsigned> a(3, 7u);
    check(a.size() == 3 && !a.empty() && a[0] == 7u && a[2] == 7u, "array fill ctor");
    a.resize(5, 9u);
    check(a.size() == 5 && a[3] == 9u && a.ptr() != nullptr, "array resize");
    unsigned sum = 0;
    for (unsigned v : a) sum += v;
    check(sum == 39u, "array range-for");

    helix::expr_vector ev(c);
    ev.push_back(c.int_const("x"));
    ev.push_back(c.int_const("y"));
    helix::array<helix::expr> ea(ev);
    check(ea.size() == 2 && helix::eq(ea[0], ev[0]) && helix::eq(ea[1], ev[1]), "array from expr_vector");

    helix::array<unsigned> empty;
    check(empty.empty() && empty.ptr() == nullptr, "empty array");
    std::cout << "[PASS] test_array_helper\n";
}

void test_solver_units_non_units_and_trail() {
    // 1. Propositional / QF_UF solver: verify unit entailment, non-unit entailment, trail & levels
    {
        helix::context c;
        helix::solver s(c, "QF_UF");
        helix::expr p = c.bool_const("p");
        helix::expr q = c.bool_const("q");
        helix::expr r = c.bool_const("r");
        helix::expr z = c.bool_const("unmentioned");
        s.add(p);
        s.add(!p || q);
        s.add(r || !q || c.bool_const("w"));
        check(s.check() == helix::sat, "trail prop sat");

        helix::expr_vector units = s.units();
        check(units.size() >= 2, "units contains deduced p and q");
        for (unsigned i = 0; i < units.size(); ++i) {
            helix::solver chk(c, "QF_UF");
            for (const auto& a : s.assertions()) chk.add(a);
            chk.add(!units[i]);
            check(chk.check() == helix::unsat, "every unit is entailed: " + units[i].to_string());
        }

        helix::expr_vector non_units = s.non_units();
        for (unsigned i = 0; i < non_units.size(); ++i) {
            helix::solver chk(c, "QF_UF");
            for (const auto& a : s.assertions()) chk.add(a);
            chk.add(!non_units[i]);
            check(chk.check() == helix::unsat, "every non-unit is entailed: " + non_units[i].to_string());
        }

        helix::array<unsigned> levels;
        helix::expr_vector tr = s.trail(levels);
        check(tr.size() == levels.size(), "trail and levels size match");
        check(tr.size() >= units.size(), "trail includes units");
        helix::model m = s.get_model();
        for (unsigned i = 0; i < tr.size(); ++i) {
            check(m.eval(tr[i]).is_true(), "SAT trail literal holds in model: " + tr[i].to_string());
        }

        // Unassigned literal returns UINT_MAX via Helix_solver_get_levels
        helix::expr_vector probe(c);
        probe.push_back(tr[0]);
        probe.push_back(z);
        unsigned lvls[2] = {123u, 456u};
        Helix_solver_get_levels(c, s, probe, 2, lvls);
        check(lvls[0] == levels[0], "get_levels matches trail(levels)[0]");
        check(lvls[1] == std::numeric_limits<unsigned>::max(), "unassigned literal level == UINT_MAX");

        // After reset, units/non_units/trail are empty
        s.reset();
        check(s.units().empty() && s.non_units().empty() && s.trail().empty(), "empty after reset");
    }

    // 2. QF_LIA + push/pop incremental trail
    {
        helix::context c;
        helix::solver s(c, "QF_LIA");
        helix::expr x = c.int_const("x");
        helix::expr y = c.int_const("y");
        s.add(x >= 1 && (x >= 5 || y >= 5));
        check(s.check() == helix::sat, "LIA trail sat");
        helix::array<unsigned> levels;
        helix::expr_vector tr = s.trail(levels);
        helix::model m = s.get_model();
        for (unsigned i = 0; i < tr.size(); ++i) {
            check(m.eval(tr[i]).is_true(), "LIA trail agrees with model: " + tr[i].to_string());
        }
        s.push();
        s.add(x <= 0);
        check(s.check() == helix::unsat, "LIA pushed unsat");
        s.pop();
        check(s.check() == helix::sat, "LIA popped sat");
    }

    // 3. BV fast-path fallback (no crash, returns empty vectors)
    {
        helix::context c;
        helix::solver s(c, "QF_BV");
        helix::expr a = c.bv_const("a", 8);
        s.add(a == 42u);
        check(s.check() == helix::sat, "BV sat");
        helix::array<unsigned> lvls;
        check(s.units().empty() && s.non_units().empty() && s.trail(lvls).empty() && lvls.empty(),
              "BV fast-path returns empty units/non_units/trail");
    }

    // 4. Error handling
    {
        helix::context c;
        helix::expr_vector empty(c);
        c.set_enable_exceptions(false);
        (void)Helix_solver_get_units(c, nullptr);
        check(c.check_error() == HELIX_INVALID_ARG, "get_units null solver");
        (void)Helix_solver_get_non_units(c, nullptr);
        check(c.check_error() == HELIX_INVALID_ARG, "get_non_units null solver");
        (void)Helix_solver_get_trail(c, nullptr);
        check(c.check_error() == HELIX_INVALID_ARG, "get_trail null solver");
        Helix_solver_get_levels(c, nullptr, empty, 0, nullptr);
        check(c.check_error() == HELIX_INVALID_ARG, "get_levels null solver");
        helix::solver s(c, "QF_UF");
        unsigned dummy = 0;
        Helix_solver_get_levels(c, s, empty, 1, &dummy);
        check(c.check_error() == HELIX_IOB, "get_levels sz > vector size");
        Helix_solver_get_levels(c, s, empty, 1, nullptr);
        check(c.check_error() == HELIX_INVALID_ARG, "get_levels null output array");
        c.set_enable_exceptions(true);
    }
    std::cout << "[PASS] test_solver_units_non_units_and_trail\n";
}

void test_to_smt2_define_fun_roundtrip_and_detach() {
    // 1. solver::to_smt2 emits (define-fun ...) and round-trips cleanly
    {
        helix::context c;
        helix::solver s(c);
        s.from_string(
            "(set-logic QF_LIA)\n"
            "(define-fun inc ((x Int)) Int (+ x 1))\n"
            "(define-fun dbl ((x Int)) Int (* 2 (inc x)))\n"
            "(declare-const a Int)\n"
            "(assert (= (dbl a) 14))\n");
        check(s.check() == helix::sat, "define-fun original sat");
        std::string smt2 = s.to_smt2("sat");
        check(smt2.find("(define-fun inc ") != std::string::npos, "to_smt2 emits define-fun inc");
        check(smt2.find("(define-fun dbl ") != std::string::npos, "to_smt2 emits define-fun dbl");

        helix::solver s2(c);
        s2.from_string(smt2.c_str());
        check(s2.check() == helix::sat, "define-fun round-trip sat");
        // Verify a == 6 uniquely
        helix::expr a = c.int_const("a");
        s2.add(a != 6);
        check(s2.check() == helix::unsat, "define-fun round-trip implies a == 6");
    }

    // 2. Quoted identifier declaration round-trip
    {
        helix::context c;
        helix::solver s(c);
        s.from_string(
            "(set-logic QF_LIA)\n"
            "(declare-const |my var| Int)\n"
            "(assert (= |my var| 99))\n");
        std::string smt2 = s.to_smt2();
        check(smt2.find("|my var|") != std::string::npos, "to_smt2 quotes identifier");
        helix::solver s2(c);
        s2.from_string(smt2.c_str());
        check(s2.check() == helix::sat, "quoted identifier round-trip sat");
    }

    // 3. context::detach() transfers raw ownership cleanly (verified leak-free by ASan)
    {
        Helix_context raw = nullptr;
        {
            helix::context c;
            raw = c.detach();
            check(raw != nullptr, "detach returns non-null handle");
        }
        Helix_ast t = Helix_mk_true(raw);
        check(Helix_get_bool_value(raw, t) == HELIX_L_TRUE, "detached context still usable");
        Helix_del_context(raw);
    }

    std::cout << "[PASS] test_to_smt2_define_fun_roundtrip_and_detach\n";
}

void test_multithreaded_r3_stress() {
    std::atomic<int> failures{0};
    std::vector<std::thread> threads;
    for (int tid = 0; tid < 8; ++tid) {
        threads.emplace_back([tid, &failures]() {
            try {
                for (int iter = 0; iter < 20; ++iter) {
                    helix::context c;
                    int val = tid * 37 + iter + 1;
                    switch (iter % 4) {
                        case 0: {
                            helix::solver s(c, "QF_BV");
                            helix::expr a = c.bv_const("a", 8), b = c.bv_const("b", 8);
                            s.add(a == static_cast<unsigned>(val) && b == 5u);
                            s.add(helix::mod(a, b) != (a % b));
                            if (s.check() != helix::unsat) ++failures;
                            break;
                        }
                        case 1: {
                            helix::solver s(c, "QF_LIA");
                            helix::expr x = c.int_const("x");
                            s.add(x == -val && helix::rem(x, -7) != -helix::mod(x, 7));
                            if (s.check() != helix::unsat) ++failures;
                            break;
                        }
                        case 2: {
                            helix::solver s(c, "QF_UF");
                            helix::expr p = c.bool_const("p"), q = c.bool_const("q");
                            s.add(p && (!p || q));
                            helix::array<unsigned> lvls;
                            if (s.check() != helix::sat || s.units().size() < 2 ||
                                s.trail(lvls).size() != lvls.size()) ++failures;
                            break;
                        }
                        case 3: {
                            helix::solver s(c);
                            std::string src =
                                "(set-logic QF_LIA)\n"
                                "(define-fun f ((x Int)) Int (+ x 3))\n"
                                "(declare-const z Int)\n"
                                "(assert (= (f z) " + std::to_string(val + 3) + "))\n";
                            s.from_string(src.c_str());
                            std::string smt = s.to_smt2("sat");
                            helix::solver s2(c);
                            s2.from_string(smt.c_str());
                            if (s2.check() != helix::sat) ++failures;
                            break;
                        }
                    }
                }
            } catch (const std::exception& e) {
                std::cerr << "Thread " << tid << " error: " << e.what() << "\n";
                ++failures;
            }
        });
    }
    for (auto& t : threads) t.join();
    check(failures.load() == 0, "multithreaded r3 stress failed");
    std::cout << "[PASS] test_multithreaded_r3_stress (8 threads x 20 solves)\n";
}

} // namespace

int run_cpp_api_parity_r3_tests() {
    test_mod_bv_and_rem_int();
    test_real_numeral_validation();
    test_array_helper();
    test_solver_units_non_units_and_trail();
    test_to_smt2_define_fun_roundtrip_and_detach();
    test_multithreaded_r3_stress();
    std::cout << "All round-3 C++20 API parity tests passed!\n";
    return 0;
}
