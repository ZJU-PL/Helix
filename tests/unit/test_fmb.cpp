#include "test_helpers.hpp"

#include "fmb/fmb_analysis.hpp"
#include "fmb/fmb_problem.hpp"
#include "fmb/fmb_solver.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/theory.hpp"
#include "util/timeout.hpp"

#include <chrono>
#include <csignal>
#include <iostream>
#include <string>
#include <thread>

using namespace helix;

static int g_passed = 0;

static void test_fmb_sort_inference_and_monotonicity() {
    // One SMT sort U, but f: U -> U and P(x) never equate arg/ret positions -> SortInference splits U!
    Theory th;
    th.set_logic(Logics::value_of("UF"));
    th.declare_sort("U", 0);
    Sort* U = th.get_sort("U");
    FunctionSymbol* f = th.declare_fun("f", std::array<Sort*, 1>{U}, U);
    FunctionSymbol* P = th.declare_fun("P", std::array<Sort*, 1>{U}, th.bool_sort());
    FunctionSymbol* c = th.declare_fun("c", {}, U);
    TermVariable* x = th.create_fresh_term_variable("x", U);
    // ∀x. P(f(x))  and  P(f(c))
    Term* a1 = th.forall(std::array<TermVariable*, 1>{x},
                         th.term(P, th.term(f, x)));
    Term* a2 = th.term(P, th.term(f, th.term(c)));
    std::vector<Term*> asserts{a1, a2};

    fmb::FmbProblem prob = fmb::build_fmb_problem(th, asserts);
    CHECK(prob.eligible);
    CHECK(!prob.trivially_unsat);
    fmb::FmbConfig cfg;
    fmb::FmbStats stats;
    fmb::FmbSignature sig = fmb::analyze_fmb_signature(prob, cfg, stats);
    CHECK(stats.orig_sorts == 1);
    // Input of f and output of f (= input of P) never equate => at least 2 inferred subsorts!
    CHECK(stats.inferred_sorts >= 2);
    // Equality-free clauses => monotonic!
    CHECK(stats.monotonic_sorts >= 2);

    std::cout << "[PASS] test_fmb_sort_inference_and_monotonicity\n";
    ++g_passed;
}

static void test_fmb_claessen_monotonicity_rejection() {
    // Regression: Claessen monotonicity MUST reject `x = y ∨ x != z` AND `x = y ∨ c != x`!
    {
        Theory th;
        th.set_logic(Logics::value_of("UF"));
        th.declare_sort("S", 0);
        Sort* S = th.get_sort("S");
        FunctionSymbol* c = th.declare_fun("c", {}, S);
        TermVariable* x = th.create_fresh_term_variable("x", S);
        TermVariable* y = th.create_fresh_term_variable("y", S);
        // `∀x, y. (x = c => x = y)` forces |S| = 1 (NOT monotonic!)
        Term* ax = th.forall(std::array<TermVariable*, 2>{x, y},
                             th.mk_implies(th.mk_eq(x, th.term(c)), th.mk_eq(x, y)));
        std::vector<Term*> asserts{ax};
        fmb::FmbProblem prob = fmb::build_fmb_problem(th, asserts);
        CHECK(prob.eligible);
        fmb::FmbConfig cfg;
        fmb::FmbStats stats;
        fmb::FmbSignature sig = fmb::analyze_fmb_signature(prob, cfg, stats);
        CHECK(stats.monotonic_sorts == 0);
    }

    std::cout << "[PASS] test_fmb_claessen_monotonicity_rejection\n";
    ++g_passed;
}

static void test_fmb_eligibility_rejections() {
    // 1. Non-enum recursive DT MUST be rejected cleanly (`eligible == false`), NEVER returning unsound sat!
    {
        Theory th;
        th.set_logic(Logics::value_of("UFDT"));
        Theory::RawDatatypeDecl nat_decl;
        nat_decl.name = "Nat";
        SortSymbol* pre_sym = th.declare_datatype_symbol("Nat", 0);
        Sort* nat_sort = th.get_sort(pre_sym, {}, {});
        DataTypeConstructor z_ctor;
        z_ctor.name = th.intern_string("Z");
        DataTypeConstructor s_ctor;
        s_ctor.name = th.intern_string("S");
        s_ctor.selectors.push_back(th.intern_string("pred"));
        s_ctor.selector_sorts.push_back(nat_sort);
        th.register_datatype_constructors(pre_sym, {}, {z_ctor, s_ctor});
        TermVariable* x = th.create_fresh_term_variable("x", nat_sort);
        FunctionSymbol* s_fn = th.instantiate_dt_constructor(pre_sym, 1, {});
        Term* a = th.forall(std::array<TermVariable*, 1>{x},
                            th.mk_not(th.mk_eq(th.term(s_fn, x), x)));
        std::vector<Term*> asserts{a};
        fmb::FmbProblem prob = fmb::build_fmb_problem(th, asserts);
        CHECK(!prob.eligible);
    }

    // 2. Width > 4 BitVec MUST be rejected cleanly (`eligible == false`)!
    {
        Theory th;
        th.set_logic(Logics::value_of("UFBV"));
        Sort* bv5 = th.get_bitvec_sort(5);
        FunctionSymbol* f = th.declare_fun("f", std::array<Sort*, 1>{bv5}, bv5);
        TermVariable* x = th.create_fresh_term_variable("x", bv5);
        Term* a = th.forall(std::array<TermVariable*, 1>{x}, th.mk_eq(th.term(f, x), x));
        std::vector<Term*> asserts{a};
        fmb::FmbProblem prob = fmb::build_fmb_problem(th, asserts);
        CHECK(!prob.eligible);
    }

    // 3. Unsupported BV-to-Int conversion (`ubv_to_int`) MUST be rejected cleanly (`eligible == false`)!
    {
        Theory th;
        th.set_logic(Logics::value_of("ALL"));
        Sort* bv3 = th.get_bitvec_sort(3);
        TermVariable* x = th.create_fresh_term_variable("x", bv3);
        Term* u2i = th.term(smtlib::UBV_TO_INT, std::array<Term*, 1>{x});
        Term* a = th.forall(std::array<TermVariable*, 1>{x},
                            th.mk_eq(u2i, th.numeral(0)));
        std::vector<Term*> asserts{a};
        fmb::FmbProblem prob = fmb::build_fmb_problem(th, asserts);
        CHECK(!prob.eligible);
    }

    std::cout << "[PASS] test_fmb_eligibility_rejections\n";
    ++g_passed;
}

static void test_fmb_function_def_elimination_and_soundness() {
    // 1. Direct C++ API check: `∀x. f(x) = g(h(x))` and `∀x,y. k(x, y) = p(y, x)` get eliminated!
    {
        Theory th;
        th.set_logic(Logics::value_of("UF"));
        th.declare_sort("S", 0);
        Sort* S = th.get_sort("S");
        FunctionSymbol* f = th.declare_fun("f", std::array<Sort*, 1>{S}, S);
        FunctionSymbol* g = th.declare_fun("g", std::array<Sort*, 1>{S}, S);
        FunctionSymbol* h = th.declare_fun("h", std::array<Sort*, 1>{S}, S);
        FunctionSymbol* k = th.declare_fun("k", std::array<Sort*, 2>{S, S}, S);
        FunctionSymbol* p = th.declare_fun("p", std::array<Sort*, 2>{S, S}, S);
        FunctionSymbol* a = th.declare_fun("a", {}, S);
        FunctionSymbol* b = th.declare_fun("b", {}, S);
        TermVariable* x = th.create_fresh_term_variable("x", S);
        TermVariable* y = th.create_fresh_term_variable("y", S);
        Term* def_f = th.forall(std::array<TermVariable*, 1>{x},
                                th.mk_eq(th.term(f, x), th.term(g, th.term(h, x))));
        Term* def_k = th.forall(std::array<TermVariable*, 2>{x, y},
                                th.mk_eq(th.term(k, x, y), th.term(p, y, x)));
        Term* use = th.mk_not(th.mk_eq(th.term(f, th.term(a)), th.term(k, th.term(a), th.term(b))));
        std::vector<Term*> asserts{def_f, def_k, use};

        fmb::FmbProblem prob = fmb::build_fmb_problem(th, asserts);
        CHECK(prob.eligible);
        CHECK(prob.funs[prob.fun_map[f]].is_eliminated);
        CHECK(prob.funs[prob.fun_map[k]].is_eliminated);
        CHECK(prob.elim_fun_defs.size() >= 2);
        fmb::FmbConfig cfg;
        fmb::FmbStats stats;
        (void)fmb::analyze_fmb_signature(prob, cfg, stats);
        CHECK(stats.eliminated_funs >= 2);
    }

    // 2. Model API (`get_model_func_interps` + `get_model_sort_universes` + `format_model`)
    //    on mixed Uninterpreted + Enum DT + small BitVec, plus tautological unused BV4 quantifier!
    {
        Theory th;
        th.set_logic(Logics::value_of("ALL"));
        th.declare_sort("Item", 0);
        Sort* Item = th.get_sort("Item");
        SortSymbol* col_sym = th.declare_datatype_symbol("Tag", 0);
        DataTypeConstructor c0{th.intern_string("T0"), {}, {}, nullptr, {}, nullptr};
        DataTypeConstructor c1{th.intern_string("T1"), {}, {}, nullptr, {}, nullptr};
        th.register_datatype_constructors(col_sym, {}, {c0, c1});
        Sort* Tag = th.get_sort(col_sym, {}, {});
        Sort* bv2 = th.get_bitvec_sort(2);
        Sort* bv4 = th.get_bitvec_sort(4);

        FunctionSymbol* tag_of = th.declare_fun("tag_of", std::array<Sort*, 1>{Item}, Tag);
        FunctionSymbol* code_of = th.declare_fun("code_of", std::array<Sort*, 1>{Tag}, bv2);
        FunctionSymbol* i0 = th.declare_fun("i0", {}, Item);
        FunctionSymbol* i1 = th.declare_fun("i1", {}, Item);
        FunctionSymbol* t0_ctor = th.instantiate_dt_constructor(col_sym, 0, {});
        FunctionSymbol* t1_ctor = th.instantiate_dt_constructor(col_sym, 1, {});

        TermVariable* v_item = th.create_fresh_term_variable("x", Item);
        TermVariable* v_bv4 = th.create_fresh_term_variable("y", bv4);
        Term* a1 = th.mk_eq(th.term(i0), th.term(i1));
        Term* a2 = th.mk_eq(th.term(tag_of, th.term(i0)), th.term(t0_ctor));
        Term* a3 = th.mk_not(th.mk_eq(th.term(code_of, th.term(t0_ctor)),
                                      th.term(code_of, th.term(t1_ctor))));
        Term* a4 = th.forall(std::array<TermVariable*, 1>{v_item},
                             th.mk_or(th.mk_eq(th.term(tag_of, v_item), th.term(t0_ctor)),
                                      th.mk_eq(th.term(tag_of, v_item), th.term(t1_ctor))));
        Term* a5 = th.forall(std::array<TermVariable*, 1>{v_bv4}, th.mk_eq(v_bv4, v_bv4));
        std::vector<Term*> asserts{a1, a2, a3, a4, a5};

        fmb::FmbSolver solver;
        CHECK(solver.solve(th, asserts, nullptr) == LBool::SAT);
        std::string err;
        CHECK(solver.check_assertions(th, asserts, err));
        auto fis = solver.get_model_func_interps(th);
        CHECK(fis.size() == 2); // tag_of and code_of (0-ary i0/i1 excluded, constructors excluded!)
        auto univs = solver.get_model_sort_universes();
        CHECK(univs.size() == 1); // ONLY uninterpreted sort Item, NOT Tag or BitVec!
        CHECK(univs[0].first == Item);
        std::string mstr = solver.format_model(th);
        CHECK(mstr.find("define-fun tag_of") != std::string::npos);
        CHECK(mstr.find("define-fun code_of") != std::string::npos);
        CHECK(mstr.find("define-fun T0") == std::string::npos);
        CHECK(mstr.find("(_ bv") != std::string::npos);
    }

    std::cout << "[PASS] test_fmb_function_def_elimination_and_soundness\n";
    ++g_passed;
}

static void test_fmb_timeout_prompt_abort() {
    // Build a sizable infinite-only UF problem (many symbols + quantified clauses + definitions)
    // to exercise timeout propagation through build_fmb_problem, analyze_fmb_signature, and FmbSolver::solve.
    Theory th;
    th.set_logic(Logics::value_of("UF"));
    th.declare_sort("U", 0);
    Sort* U = th.get_sort("U");

    FunctionSymbol* inj = th.declare_fun("inj", std::array<Sort*, 1>{U}, U);
    FunctionSymbol* c0 = th.declare_fun("c0", {}, U);
    TermVariable* x = th.create_fresh_term_variable("x", U);
    TermVariable* y = th.create_fresh_term_variable("y", U);

    std::vector<Term*> asserts;
    asserts.reserve(1600);
    // Infinite-only core: injective non-surjective `inj` (no finite model exists).
    asserts.push_back(th.forall(std::array<TermVariable*, 2>{x, y},
                                th.mk_implies(th.mk_eq(th.term(inj, x), th.term(inj, y)),
                                              th.mk_eq(x, y))));
    asserts.push_back(th.forall(std::array<TermVariable*, 1>{x},
                                th.mk_not(th.mk_eq(th.term(inj, x), th.term(c0)))));

    // Add many auxiliary functions, predicates, definitions, and quantified clauses to make
    // problem construction and signature/monotonicity analysis non-trivial.
    constexpr uint32_t kNumSyms = 120;
    std::vector<FunctionSymbol*> funs;
    std::vector<FunctionSymbol*> preds;
    funs.reserve(kNumSyms);
    preds.reserve(kNumSyms);
    for (uint32_t i = 0; i < kNumSyms; ++i) {
        funs.push_back(th.declare_fun("f_" + std::to_string(i), std::array<Sort*, 1>{U}, U));
        preds.push_back(th.declare_fun("P_" + std::to_string(i), std::array<Sort*, 2>{U, U}, th.bool_sort()));
    }
    for (uint32_t i = 0; i < kNumSyms; ++i) {
        FunctionSymbol* fi = funs[i];
        FunctionSymbol* fnxt = funs[(i + 1) % kNumSyms];
        FunctionSymbol* pi = preds[i];
        FunctionSymbol* pnxt = preds[(i + 1) % kNumSyms];
        asserts.push_back(th.forall(std::array<TermVariable*, 2>{x, y},
                                    th.mk_implies(th.term(pi, x, y),
                                                  th.term(pnxt, th.term(fi, x), th.term(fnxt, y)))));
        asserts.push_back(th.forall(std::array<TermVariable*, 2>{x, y},
                                    th.mk_or(th.mk_eq(th.term(fi, x), th.term(fnxt, y)),
                                             th.term(pi, y, x))));
        asserts.push_back(th.forall(std::array<TermVariable*, 1>{x},
                                    th.mk_or(th.term(pi, x, th.term(c0)),
                                             th.mk_not(th.term(pnxt, th.term(fi, x), x)))));
    }

    // 1. Already-cancelled TimeoutHandler: immediate abort in build_fmb_problem and FmbSolver::solve.
    {
        TimeoutHandler cancelled;
        cancelled.request_cancel();
        const auto t0 = std::chrono::steady_clock::now();
        fmb::FmbProblem prob = fmb::build_fmb_problem(th, asserts, &cancelled);
        const auto elapsed_ms =
            std::chrono::duration_cast<std::chrono::milliseconds>(std::chrono::steady_clock::now() - t0).count();
        CHECK(prob.timed_out);
        CHECK(!prob.eligible);
        CHECK(!prob.trivially_unsat);
        CHECK(elapsed_ms < 500);

        fmb::FmbSolver solver;
        const auto t1 = std::chrono::steady_clock::now();
        LBool res = solver.solve(th, asserts, &cancelled);
        const auto solve_ms =
            std::chrono::duration_cast<std::chrono::milliseconds>(std::chrono::steady_clock::now() - t1).count();
        CHECK(res == LBool::UNKNOWN);
        CHECK(solver.stats().tuples_tried == 0);
        CHECK(solve_ms < 500);
    }

    // 2. Already-expired deadline (and external timeout flag): immediate abort across build, analysis, and solve.
    {
        TimeoutHandler expired;
        expired.set_timeout_ms(1);
        std::this_thread::sleep_for(std::chrono::milliseconds(5));

        const auto t0 = std::chrono::steady_clock::now();
        fmb::FmbProblem prob = fmb::build_fmb_problem(th, asserts, &expired);
        const auto build_ms =
            std::chrono::duration_cast<std::chrono::milliseconds>(std::chrono::steady_clock::now() - t0).count();
        CHECK(prob.timed_out);
        CHECK(!prob.eligible);
        CHECK(build_ms < 500);

        // Build once without timeout, then verify analyze_fmb_signature aborts immediately on expired timeout.
        fmb::FmbProblem full_prob = fmb::build_fmb_problem(th, asserts, nullptr);
        CHECK(full_prob.eligible);
        CHECK(!full_prob.timed_out);

        volatile std::sig_atomic_t ext_timeout = 1;
        TimeoutHandler ext_expired;
        ext_expired.set_external_flags(nullptr, &ext_timeout);
        fmb::FmbConfig cfg;
        fmb::FmbStats stats;
        const auto t1 = std::chrono::steady_clock::now();
        fmb::FmbSignature sig = fmb::analyze_fmb_signature(full_prob, cfg, stats, &ext_expired);
        const auto ana_ms =
            std::chrono::duration_cast<std::chrono::milliseconds>(std::chrono::steady_clock::now() - t1).count();
        CHECK(sig.timed_out);
        CHECK(sig.num_dims == 0);
        CHECK(ana_ms < 500);

        fmb::FmbSolver solver;
        const auto t2 = std::chrono::steady_clock::now();
        LBool res = solver.solve(th, asserts, &expired);
        const auto solve_ms =
            std::chrono::duration_cast<std::chrono::milliseconds>(std::chrono::steady_clock::now() - t2).count();
        CHECK(res == LBool::UNKNOWN);
        CHECK(solver.stats().tuples_tried == 0);
        CHECK(solve_ms < 500);
    }

    // 3. Deterministic mid-construction and mid-analysis timeout aborts via virtual TimeoutHandler override.
    {
        struct CountingTimeoutHandler final : TimeoutHandler {
            uint64_t trigger_after = 0;
            mutable uint64_t polls = 0;
            explicit CountingTimeoutHandler(uint64_t n) : trigger_after(n) {}
            bool is_termination_requested() const override {
                return ++polls > trigger_after;
            }
        };

        // Trigger timeout after several assertions inside build_fmb_problem.
        CountingTimeoutHandler mid_build(10);
        fmb::FmbProblem prob = fmb::build_fmb_problem(th, asserts, &mid_build);
        CHECK(prob.timed_out);
        CHECK(!prob.eligible);
        CHECK(!prob.trivially_unsat);
        CHECK(mid_build.polls > 10);

        // Trigger timeout mid-way through analyze_fmb_signature (after entry check passes).
        fmb::FmbProblem full_prob = fmb::build_fmb_problem(th, asserts, nullptr);
        CHECK(full_prob.eligible);
        CountingTimeoutHandler mid_ana(3);
        fmb::FmbConfig cfg;
        fmb::FmbStats stats;
        fmb::FmbSignature sig = fmb::analyze_fmb_signature(full_prob, cfg, stats, &mid_ana);
        CHECK(sig.timed_out);
        CHECK(sig.num_dims == 0);
        CHECK(mid_ana.polls > 3);
    }

    // 4. Short active wall-clock deadline during FmbSolver::solve: aborts promptly and returns UNKNOWN
    //    without crashing, and subsequent solve() on a simple SAT problem recovers cleanly.
    {
        TimeoutHandler short_to;
        short_to.set_timeout_ms(50);
        fmb::FmbSolver solver;
        const auto t0 = std::chrono::steady_clock::now();
        LBool res = solver.solve(th, asserts, &short_to);
        const auto elapsed_ms =
            std::chrono::duration_cast<std::chrono::milliseconds>(std::chrono::steady_clock::now() - t0).count();
        CHECK(res == LBool::UNKNOWN);
        CHECK(elapsed_ms < 1500);

        // Clean recovery on a simple finite SAT problem with no timeout.
        std::vector<Term*> simple{
            th.forall(std::array<TermVariable*, 1>{x}, th.mk_eq(th.term(funs[0], x), th.term(c0)))
        };
        CHECK(solver.solve(th, simple, nullptr) == LBool::SAT);
    }

    std::cout << "[PASS] test_fmb_timeout_prompt_abort\n";
    ++g_passed;
}

static void test_fmb_ground_clause_at_clause_cap_no_crash() {
    // Regression from smtfuzz (UF s312416 / s315226): when `emitted` reaches `max_ground_clauses`,
    // a subsequent ground clause (`nreps == 0`) must NOT enter the CEGAR `DeferredClause` path
    // (where `dc.check_at_depth.resize(0)` caused a null dereference on `dc.check_at_depth[0]`).
    Theory th;
    th.set_logic(Logics::value_of("UF"));
    th.declare_sort("S0", 0);
    Sort* S0 = th.get_sort("S0");
    FunctionSymbol* p = th.declare_fun("P", std::array<Sort*, 1>{S0}, th.bool_sort());
    FunctionSymbol* q = th.declare_fun("Q", std::array<Sort*, 2>{S0, S0}, th.bool_sort());
    FunctionSymbol* c0 = th.declare_fun("c0", {}, S0);
    FunctionSymbol* c1 = th.declare_fun("c1", {}, S0);
    FunctionSymbol* b0 = th.declare_fun("b0", {}, th.bool_sort());
    FunctionSymbol* b1 = th.declare_fun("b1", {}, th.bool_sort());
    FunctionSymbol* b2 = th.declare_fun("b2", {}, th.bool_sort());
    TermVariable* x = th.create_fresh_term_variable("x", S0);
    TermVariable* y = th.create_fresh_term_variable("y", S0);

    std::vector<Term*> asserts{
        th.mk_not(th.mk_eq(th.term(c0), th.term(c1))),
        th.forall(std::array<TermVariable*, 2>{x, y},
                  th.mk_or(th.term(q, x, y), th.term(p, x))),
        th.mk_or(th.term(b0), th.term(b1)),
        th.mk_or(th.mk_not(th.term(b0)), th.term(b2)),
        th.term(b2),
    };

    fmb::FmbConfig cfg;
    cfg.max_ground_clauses = 1; // Force `emitted >= max_ground_clauses` before trailing ground clauses!
    fmb::FmbSolver solver(cfg);
    LBool res = solver.solve(th, asserts, nullptr);
    CHECK(res == LBool::SAT || res == LBool::UNKNOWN);
    if (res == LBool::SAT) {
        std::string err;
        CHECK(solver.check_assertions(th, asserts, err));
    }

    std::cout << "[PASS] test_fmb_ground_clause_at_clause_cap_no_crash\n";
    ++g_passed;
}

int run_fmb_tests() {
    g_passed = 0;
    test_fmb_sort_inference_and_monotonicity();
    test_fmb_claessen_monotonicity_rejection();
    test_fmb_eligibility_rejections();
    test_fmb_function_def_elimination_and_soundness();
    test_fmb_timeout_prompt_abort();
    test_fmb_ground_clause_at_clause_cap_no_crash();
    std::cout << "All " << g_passed << " fmb unit tests passed!\n";
    return 0;
}
