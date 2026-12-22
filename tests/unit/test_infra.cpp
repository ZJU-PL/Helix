#include "dpll/dpll_engine.hpp"
#include "logic/logics.hpp"
#include "logic/theory.hpp"
#include "option/option_map.hpp"
#include "smtlib2/helix_solver.hpp"
#include "smtlib2/smtlib2_parser.hpp"
#include "util/error_boundary.hpp"
#include "util/logger.hpp"
#include "util/signal_handler.hpp"
#include "util/statistics.hpp"
#include "util/timeout.hpp"

#include <atomic>
#include <chrono>
#include <csignal>
#include <cstdlib>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <thread>
#include <vector>

#define CHECK(cond)                                                              \
    do {                                                                         \
        if (!(cond)) {                                                           \
            std::cerr << "FAIL " << __FILE__ << ":" << __LINE__ << ": " #cond    \
                      << "\n";                                                   \
            std::exit(1);                                                        \
        }                                                                        \
    } while (0)

using namespace helix;

static int g_passed = 0;

struct SilentLogger : public LogProxy {
    SilentLogger() { set_loglevel(LOGLEVEL_OFF); }
    void log(int, const std::string&) override {}
};

static void test_stats_registry() {
    StatsRegistry reg;
    uint32_t c_hits = reg.new_counter("hits", "cache hits");
    uint32_t c_max = reg.new_counter("max_depth");
    reg.inc(c_hits);
    reg.inc(c_hits, 4);
    CHECK(reg.get_counter(c_hits) == 5);
    reg.set(c_hits, 10);
    CHECK(reg.get_counter(c_hits) == 10);
    reg.max_update(c_max, 3);
    reg.max_update(c_max, 7);
    reg.max_update(c_max, 5);
    CHECK(reg.get_counter(c_max) == 7);

    // Re-entrant wall timer: nested scope must not double-count.
    uint32_t t_wall = reg.new_timer("wall_op", "wall timer", TimerMode::WALL);
    uint32_t t_cpu = reg.new_timer("cpu_op", "cpu timer", TimerMode::CPU_SELF);
    {
        auto outer = reg.scope_timer(t_wall);
        {
            auto inner = reg.scope_timer(t_wall);
            std::this_thread::sleep_for(std::chrono::milliseconds(5));
        }
        std::this_thread::sleep_for(std::chrono::milliseconds(5));
    }
    double ws = reg.get_timer_seconds(t_wall);
    CHECK(ws >= 0.008);
    CHECK(ws < 2.0);
    {
        auto ct = reg.scope_timer(t_cpu);
        volatile uint64_t sink = 0;
        for (uint64_t i = 0; i < 200000; ++i) sink += i;
        (void)sink;
    }
    CHECK(reg.get_timer_seconds(t_cpu) >= 0.0);

    // State tracker.
    uint32_t s_a = reg.new_state("parse");
    uint32_t s_b = reg.new_state("solve");
    reg.enter_state(s_a);
    {
        auto sc = reg.scope_state(s_b);
        CHECK(reg.current_state() == s_b);
        std::this_thread::sleep_for(std::chrono::milliseconds(2));
    }
    CHECK(reg.current_state() == s_a);
    CHECK(reg.get_state_visits(s_a) == 2);
    CHECK(reg.get_state_visits(s_b) == 1);
    CHECK(reg.get_state_seconds(s_b) >= 0.001);
    CHECK(reg.state_transitions().size() == 3);

    std::string smt = reg.format_smtlib_fields();
    CHECK(smt.find(":hits 10") != std::string::npos);
    CHECK(smt.find(":max-depth 7") != std::string::npos);
    CHECK(smt.find(":wall-op ") != std::string::npos);
    CHECK(smt.find(":cpu-op ") != std::string::npos);

    std::string rep = reg.format_report("Unit");
    CHECK(rep.find("=== Unit ===") != std::string::npos);
    CHECK(rep.find("phase.solve") != std::string::npos);
    CHECK(rep.find("wall_op") != std::string::npos);

    std::string sh = reg.format_short();
    CHECK(sh.find("hits=10") != std::string::npos);

    reg.reset_values();
    CHECK(reg.get_counter(c_hits) == 0);
    CHECK(reg.get_timer_seconds(t_wall) == 0.0);
    CHECK(reg.get_state_visits(s_a) == 0);
    CHECK(reg.state_transitions().empty());

    std::cout << "[PASS] test_stats_registry\n";
    ++g_passed;
}

static void test_solver_stats_integration() {
    SilentLogger log;
    OptionMap options(log, false);
    options.set(":print-success", false);
    HelixSolver solver(options);
    std::ostringstream out;
    SMTLIB2Parser parser(solver, options, out);
    parser.parse_string(R"(
        (set-logic QF_UF)
        (declare-sort U 0)
        (declare-const a U)
        (declare-const b U)
        (declare-const c U)
        (assert (= a b))
        (assert (= b c))
        (assert (distinct a c))
        (check-sat)
        (get-info :all-statistics)
    )");
    std::string res = out.str();
    CHECK(res.find("unsat") != std::string::npos);
    CHECK(res.find(":decisions ") != std::string::npos);
    CHECK(res.find(":conflicts ") != std::string::npos);
    CHECK(res.find(":check-sat-calls 1") != std::string::npos);
    CHECK(res.find(":unsat-results 1") != std::string::npos);
    CHECK(res.find(":time-total ") != std::string::npos);
    CHECK(res.find(":cpu-time ") != std::string::npos);
    CHECK(res.find(":time-clausify ") != std::string::npos);
    CHECK(res.find(":time-solve ") != std::string::npos);
    CHECK(res.find(":core-preproc-runs 1") != std::string::npos);

    std::string rep = solver.statistics_report();
    CHECK(rep.find("phase.core_preproc") != std::string::npos);
    CHECK(rep.find("phase.clausify") != std::string::npos);
    CHECK(rep.find("phase.cdcl_t") != std::string::npos);
    CHECK(rep.find("phase.done") != std::string::npos);

    std::string sh = solver.format_statistics_short();
    CHECK(sh.find("check_sat_calls=1") != std::string::npos);

    std::cout << "[PASS] test_solver_stats_integration\n";
    ++g_passed;
}

static void test_signal_handler_and_cancellation() {
    volatile std::sig_atomic_t ext_cancel = 0;
    volatile std::sig_atomic_t ext_timeout = 0;

    // 1. TimeoutHandler distinguishes cancellation from deadline/external timeout.
    {
        TimeoutHandler th;
        th.set_external_flags(&ext_cancel, &ext_timeout);
        CHECK(!th.is_termination_requested());
        CHECK(!th.is_cancelled());

        ext_cancel = 1;
        CHECK(th.is_cancelled());
        CHECK(th.is_termination_requested());
        th.reset_cancel(); // must not clear external signal flag
        CHECK(th.is_cancelled());
        ext_cancel = 0;

        ext_timeout = 1;
        CHECK(!th.is_cancelled());
        CHECK(th.is_external_timeout());
        CHECK(th.is_termination_requested());
        ext_timeout = 0;
    }

    // 2. DPLLEngine reports INCOMPLETE_CANCELLED on cancel and INCOMPLETE_TIMEOUT on timeout.
    {
        SilentLogger log;
        Theory th;
        th.set_logic(Logics::value_of("QF_UF"));
        TimeoutHandler to;
        to.set_external_flags(&ext_cancel, &ext_timeout);
        DPLLEngine eng(th, log, &to);
        auto* p = eng.create_bool_var();
        (void)p;
        ext_cancel = 1;
        CHECK(eng.solve());
        CHECK(eng.get_completeness() == DPLLEngine::INCOMPLETE_CANCELLED);

        ext_cancel = 0;
        ext_timeout = 1;
        CHECK(eng.solve());
        CHECK(eng.get_completeness() == DPLLEngine::INCOMPLETE_TIMEOUT);
        ext_timeout = 0;
    }

    // 3. Real POSIX SignalGuard: SIGINT sets cancel flag, SIGALRM sets timeout flag.
#if defined(__unix__) || defined(__APPLE__)
    {
        SignalGuard guard;
        CHECK(SignalHandler::received_signal() == 0);
        CHECK(!SignalHandler::cancel_requested());
        CHECK(!SignalHandler::timeout_requested());
        CHECK(SignalHandler::canonical_exit_code(SIGALRM) == SignalHandler::EXIT_SIGALRM);
        CHECK(SignalHandler::canonical_exit_code(SIGXCPU) == SignalHandler::EXIT_SIGXCPU);
        CHECK(SignalHandler::canonical_exit_code(SIGINT) == SignalHandler::EXIT_SIGINT);
        CHECK(SignalHandler::canonical_exit_code(SIGTERM) == SignalHandler::EXIT_SIGTERM);

        std::raise(SIGINT);
        CHECK(SignalHandler::cancel_requested());
        CHECK(SignalHandler::received_signal() == SIGINT);

        SignalHandler::reset_flags();
        std::raise(SIGALRM);
        CHECK(SignalHandler::timeout_requested());
        CHECK(!SignalHandler::cancel_requested());
        CHECK(SignalHandler::received_signal() == SIGALRM);
        SignalHandler::reset_flags();
    }

    // 4. HelixSolver bound to SignalHandler flags reports :reason-unknown canceled.
    {
        SignalGuard guard;
        SilentLogger log;
        OptionMap options(log, false);
        options.set(":print-success", false);
        HelixSolver solver(options);
        solver.attach_signal_flags(SignalHandler::cancel_flag(), SignalHandler::timeout_flag());
        std::raise(SIGTERM);
        std::ostringstream out;
        SMTLIB2Parser parser(solver, options, out);
        parser.parse_string(R"(
            (set-logic QF_UF)
            (declare-const p Bool)
            (assert p)
            (check-sat)
            (get-info :reason-unknown)
        )");
        std::string res = out.str();
        CHECK(res.find("unknown") != std::string::npos);
        CHECK(res.find("cancelled") != std::string::npos);
        SignalHandler::reset_flags();
    }
#endif

    std::cout << "[PASS] test_signal_handler_and_cancellation\n";
    ++g_passed;
}

static void test_owning_solver_and_boundary() {
    // 1. Self-contained owning HelixSolver() requires no external OptionMap or LogProxy.
    {
        HelixSolver solver;
        solver.options().set(":print-success", false);
        std::ostringstream out;
        SMTLIB2Parser parser(solver, solver.options(), out);
        parser.parse_string(R"(
            (set-logic QF_BV)
            (declare-const x (_ BitVec 8))
            (assert (= (bvadd x #x01) #x00))
            (check-sat)
        )");
        CHECK(out.str().find("sat") != std::string::npos);
    }

    // 2. Uniform exception boundary maps C++ exceptions to status + message.
    {
        std::string err;
        CHECK(run_exception_boundary(err, [] {}) == BoundaryStatus::OK);
        CHECK(err.empty());

        CHECK(run_exception_boundary(err, [] { throw SMTLIBException("bad input"); }) ==
              BoundaryStatus::SOLVER_ERROR);
        CHECK(err == "bad input");

        CHECK(run_exception_boundary(err, [] { throw std::invalid_argument("null handle"); }) ==
              BoundaryStatus::INVALID_ARGUMENT);
        CHECK(err == "null handle");

        CHECK(run_exception_boundary(err, [] { throw std::bad_alloc(); }) ==
              BoundaryStatus::OUT_OF_MEMORY);

        CHECK(run_exception_boundary(err, [] { throw std::runtime_error("boom"); }) ==
              BoundaryStatus::INTERNAL_ERROR);
        CHECK(err == "boom");

        CHECK(run_exception_boundary(err, [] { throw 42; }) == BoundaryStatus::INTERNAL_ERROR);
    }

    std::cout << "[PASS] test_owning_solver_and_boundary\n";
    ++g_passed;
}

static void test_multithreaded_rational_and_solvers() {
    constexpr int kThreads = 8;
    std::atomic<int> failures{0};
    std::vector<std::thread> threads;
    threads.reserve(kThreads);
    for (int t = 0; t < kThreads; ++t) {
        threads.emplace_back([t, &failures]() {
            try {
                // Stress thread-local BigRatPool and atomic BigRat refcount on >63-bit values.
                BigInt base = BigInt::pow2(100) + BigInt(t + 1);
                Rational acc = Rational::value_of(base, BigInt(3));
                for (int i = 0; i < 200; ++i) {
                    Rational step = Rational::value_of(BigInt::pow2(90) + BigInt(i));
                    Rational tmp = acc + step;
                    Rational copy = tmp;
                    acc = copy - step;
                }
                if (acc != Rational::value_of(base, BigInt(3))) {
                    failures.fetch_add(1, std::memory_order_relaxed);
                    return;
                }

                // Independent owning HelixSolver instances solving QF_LIA and QF_BV concurrently.
                for (int iter = 0; iter < 5; ++iter) {
                    HelixSolver solver;
                    solver.options().set(":print-success", false);
                    std::ostringstream out;
                    SMTLIB2Parser parser(solver, solver.options(), out);
                    parser.parse_string(R"(
                        (set-logic QF_LIA)
                        (declare-const x Int)
                        (declare-const y Int)
                        (assert (>= x 100000000000000000000000000000))
                        (assert (= y (+ x 42)))
                        (assert (< y 100000000000000000000000000040))
                        (check-sat)
                    )");
                    if (out.str().find("unsat") == std::string::npos) {
                        failures.fetch_add(1, std::memory_order_relaxed);
                        return;
                    }
                    solver.reset();
                    std::ostringstream out2;
                    SMTLIB2Parser parser2(solver, solver.options(), out2);
                    parser2.parse_string(R"(
                        (set-logic QF_BV)
                        (declare-const x (_ BitVec 16))
                        (assert (= (bvadd x #x0001) #x0000))
                        (check-sat)
                    )");
                    if (out2.str().find("sat") == std::string::npos) {
                        failures.fetch_add(1, std::memory_order_relaxed);
                        return;
                    }
                }
            } catch (...) {
                failures.fetch_add(1, std::memory_order_relaxed);
            }
        });
    }
    for (auto& th : threads) th.join();
    CHECK(failures.load() == 0);

    std::cout << "[PASS] test_multithreaded_rational_and_solvers\n";
    ++g_passed;
}

int run_infra_tests() {
    test_stats_registry();
    test_solver_stats_integration();
    test_signal_handler_and_cancellation();
    test_owning_solver_and_boundary();
    test_multithreaded_rational_and_solvers();
    std::cout << "All " << g_passed << " infra tests passed!\n";
    return 0;
}
