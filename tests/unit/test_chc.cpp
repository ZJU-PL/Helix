#include "test_helpers.hpp"

#include "chc/chc_abstraction.hpp"
#include "chc/chc_accel.hpp"
#include "chc/chc_bit_ic3.hpp"
#include "chc/chc_bv_encoding.hpp"
#include "chc/chc_bv_signed.hpp"
#include "chc/chc_cegar.hpp"
#include "chc/chc_clause.hpp"
#include "chc/chc_convex_closure.hpp"
#include "chc/chc_global_guide.hpp"
#include "chc/chc_parser.hpp"
#include "chc/chc_pred_store.hpp"
#include "chc/chc_preprocessor.hpp"
#include "chc/chc_prop_solver.hpp"
#include "chc/chc_quant_array.hpp"
#include "chc/chc_solver.hpp"
#include "chc/chc_spacer.hpp"
#include "chc/chc_spacer_iuc.hpp"
#include "chc/chc_symex.hpp"
#include "chc/chc_template_interp.hpp"
#include "chc/chc_tpa.hpp"
#include "chc/chc_tree_interp.hpp"
#include "chc/chc_verifier.hpp"
#include "model/mbp/mbi.hpp"
#include "logic/smtlib_constants.hpp"
#include "smtlib2/helix_solver.hpp"
#include "smtlib2/smtlib2_parser.hpp"

#include <iostream>
#include <sstream>
#include <string>
#include <vector>

using namespace helix;
using namespace helix::chc;
using helix_test::run_smt2;
using helix_test::trim;

#define CHECK_MSG(cond, msg) ::helix_test::check((cond), std::string(msg).c_str(), __LINE__)

namespace {

int g_passed = 0;

ChcProblem parse_horn_script(Theory& th, const std::string& smt2, bool& ok, std::string& err) {
    HelixSolver hs;
    hs.set_option(":print-success", false);
    hs.set_option(":produce-assertions", true);
    std::istringstream iss(smt2);
    std::ostringstream oss;
    SMTLIB2Parser parser(hs, hs.options(), oss);
    parser.parse_stream(iss);

    ChcTermTranslator tr(hs.theory(), th);
    tr.clone_declarations();
    std::vector<Term*> assertions;
    for (Term* a : hs.get_assertions()) {
        assertions.push_back(tr.translate_term(a));
    }
    ChcParseResult pr = ChcParser::parse_assertions(th, assertions);
    ok = pr.ok;
    err = pr.error;
    if (pr.ok && pr.problem) return std::move(*pr.problem);
    ChcProblem empty(th);
    return empty;
}

void test_parser_and_non_horn_rejection() {
    Theory th;
    th.set_logic(Logics::all_logic());
    bool ok = false;
    std::string err;

    // Valid Horn clauses covering forall, implicit universal, conjunction split, not-exists query, let, define-fun
    ChcProblem prob = parse_horn_script(th, R"(
        (set-logic HORN)
        (declare-fun P (Int) Bool)
        (declare-fun Q (Int) Bool)
        (define-fun inc ((x Int)) Int (+ x 1))
        (assert (and (P 0) (forall ((x Int)) (=> (P x) (let ((y (inc x))) (P y))))))
        (assert (forall ((x Int)) (=> (P x) (Q x))))
        (assert (not (exists ((x Int)) (and (Q x) (< x 0)))))
    )", ok, err);
    CHECK_MSG(ok, "valid HORN script should parse: " + err);
    CHECK(prob.rels.size() == 2);
    CHECK(prob.clauses.size() == 4);
    CHECK(prob.has_queries());
    CHECK(prob.is_linear());

    // Non-Horn clause (disjunction of two positive relation applications) must be rejected
    Theory th2;
    th2.set_logic(Logics::all_logic());
    bool ok2 = true;
    std::string err2;
    (void)parse_horn_script(th2, R"(
        (set-logic HORN)
        (declare-fun P (Int) Bool)
        (declare-fun Q (Int) Bool)
        (assert (forall ((x Int)) (or (P x) (Q x))))
    )", ok2, err2);
    CHECK(!ok2);
    CHECK(err2.find("Non-Horn") != std::string::npos);

    std::cout << "[PASS] test_parser_and_non_horn_rejection\n";
    ++g_passed;
}

void test_verifier_solution_and_cex() {
    Theory th;
    th.set_logic(Logics::all_logic());
    bool ok = false;
    std::string err;
    ChcProblem prob = parse_horn_script(th, R"(
        (set-logic HORN)
        (declare-fun Inv (Int) Bool)
        (assert (Inv 0))
        (assert (forall ((x Int)) (=> (Inv x) (Inv (+ x 1)))))
        (assert (forall ((x Int)) (=> (and (Inv x) (< x 0)) false)))
    )", ok, err);
    CHECK(ok);
    CHECK(prob.rels.size() == 1);

    Sort* is = th.int_sort();
    Sort* i2[2] = {is, is};
    TermVariable* p0 = prob.rels[0].canonical_params[0];

    // Valid invariant: p0 >= 0
    ChcSolution good_sol;
    good_sol.set(0, prob.rels[0].fn, prob.rels[0].canonical_params,
                 th.term(th.get_function(">=", i2), p0, th.numeral(0, is)));
    std::string verr;
    CHECK_MSG(ChcVerifier::verify_solution(prob, good_sol, verr), "good invariant must verify: " + verr);

    // Invalid invariant (too weak: true violates query)
    ChcSolution weak_sol;
    weak_sol.set(0, prob.rels[0].fn, prob.rels[0].canonical_params, th.true_term());
    CHECK(!ChcVerifier::verify_solution(prob, weak_sol, verr));

    // Invalid invariant (not inductive: p0 == 0 fails transition)
    ChcSolution non_ind;
    non_ind.set(0, prob.rels[0].fn, prob.rels[0].canonical_params, th.mk_eq(p0, th.numeral(0, is)));
    CHECK(!ChcVerifier::verify_solution(prob, non_ind, verr));

    // Counterexample verification: valid CEX passes, bogus/cyclic CEX fails
    Theory th_u;
    th_u.set_logic(Logics::all_logic());
    ChcProblem uprob = parse_horn_script(th_u, R"(
        (set-logic HORN)
        (declare-fun P (Int) Bool)
        (assert (P 0))
        (assert (forall ((x Int)) (=> (P x) (P (+ x 1)))))
        (assert (forall ((x Int)) (=> (and (P x) (= x 2)) false)))
    )", ok, err);
    CHECK(ok);
    SymexConfig sc;
    sc.max_depth = 10;
    SymexResult sr = ChcSymex::solve(uprob, sc);
    CHECK(sr.status == LBool::UNSAT);
    CHECK_MSG(ChcVerifier::verify_counterexample(uprob, sr.cex, verr), "symex CEX must verify: " + verr);

    // Corrupt CEX root to point to non-query clause -> must fail verification
    ChcCounterexample bad_cex = sr.cex;
    bad_cex.root = 0;
    CHECK(!ChcVerifier::verify_counterexample(uprob, bad_cex, verr));

    // Cyclic CEX -> must fail verification
    ChcCounterexample cyc_cex = sr.cex;
    if (!cyc_cex.nodes.empty()) {
        cyc_cex.nodes[0].children = {0};
        CHECK(!ChcVerifier::verify_counterexample(uprob, cyc_cex, verr));
    }

    std::cout << "[PASS] test_verifier_solution_and_cex\n";
    ++g_passed;
}

void test_preprocessor_and_back_translation() {
    Theory th;
    th.set_logic(Logics::all_logic());
    bool ok = false;
    std::string err;

    // Chain with constant arg, unused dead arg, inlinable intermediate predicate, and unreachable predicate
    ChcProblem prob = parse_horn_script(th, R"(
        (set-logic HORN)
        (declare-fun Dead (Int) Bool)
        (declare-fun A (Int Int Int) Bool)
        (declare-fun B (Int Int Int) Bool)
        (declare-fun Loop (Int Int Int) Bool)
        (assert (forall ((u Int)) (=> (Dead u) (Dead (+ u 1)))))
        (assert (forall ((dead Int)) (A 0 42 dead)))
        (assert (forall ((x Int) (c Int) (d Int)) (=> (A x c d) (B x c d))))
        (assert (forall ((x Int) (c Int) (d Int)) (=> (B x c d) (Loop x c d))))
        (assert (forall ((x Int) (c Int) (d Int)) (=> (Loop x c d) (Loop (+ x 1) c (+ d 7)))))
        (assert (forall ((x Int) (c Int) (d Int)) (=> (and (Loop x c d) (or (< x 0) (not (= c 42)))) false)))
    )", ok, err);
    CHECK(ok);

    PreprocConfig pcfg;
    PreprocResult pr = ChcPreprocessor::run(prob, pcfg);
    CHECK(pr.problem != nullptr);
    // Dead, A, B should be pruned/inlined; unused arg `d` and constant arg `c=42` simplified!
    CHECK(pr.problem->rels.size() <= prob.rels.size());

    ChcSolution sol;
    if (pr.solved_trivially_sat) {
        sol = pr.trivial_solution;
    } else {
        CegarConfig ccfg;
        CegarResult cr = ChcCegar::solve(*pr.problem, ccfg);
        CHECK(cr.status == LBool::SAT);
        sol = pr.back_translators.translate_solution(th, std::move(cr.solution));
    }
    std::string verr;
    CHECK_MSG(ChcVerifier::verify_solution(prob, sol, verr),
              "Back-translated preprocessed solution must verify on ORIGINAL clauses: " + verr);

    std::cout << "[PASS] test_preprocessor_and_back_translation\n";
    ++g_passed;
}

void test_symex_bfs_dfs_nonlinear_and_bv() {
    // 1. Nonlinear UNSAT counterexample via Symex
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun R (Int) Bool)
            (assert (R 1))
            (assert (forall ((a Int) (b Int)) (=> (and (R a) (R b)) (R (+ a b)))))
            (assert (forall ((x Int)) (=> (and (R x) (= x 4)) false)))
        )", ok, err);
        CHECK(ok);

        SymexConfig bfs_cfg;
        bfs_cfg.max_depth = 8;
        bfs_cfg.use_dfs = false;
        SymexResult r_bfs = ChcSymex::solve(prob, bfs_cfg);
        CHECK(r_bfs.status == LBool::UNSAT);
        std::string verr;
        CHECK_MSG(ChcVerifier::verify_counterexample(prob, r_bfs.cex, verr), verr);

        SymexConfig dfs_cfg;
        dfs_cfg.max_depth = 8;
        dfs_cfg.use_dfs = true;
        SymexResult r_dfs = ChcSymex::solve(prob, dfs_cfg);
        CHECK(r_dfs.status == LBool::UNSAT);
        CHECK_MSG(ChcVerifier::verify_counterexample(prob, r_dfs.cex, verr), verr);
    }

    // 2. Native BV Symex (CaDiCaL) on shallow BV overflow UNSAT
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun S ((_ BitVec 8)) Bool)
            (assert (S (_ bv253 8)))
            (assert (forall ((x (_ BitVec 8))) (=> (S x) (S (bvadd x (_ bv1 8))))))
            (assert (forall ((x (_ BitVec 8))) (=> (and (S x) (= x (_ bv0 8))) false)))
        )", ok, err);
        CHECK(ok);
        SymexConfig sc;
        sc.max_depth = 10;
        SymexResult sr = ChcSymex::solve(prob, sc);
        CHECK(sr.status == LBool::UNSAT);
        std::string verr;
        CHECK_MSG(ChcVerifier::verify_counterexample(prob, sr.cex, verr), verr);
    }

    std::cout << "[PASS] test_symex_bfs_dfs_nonlinear_and_bv\n";
    ++g_passed;
}

void test_cegar_template_counting_loop_and_octagon() {
    // 1. Counting loop to 100000: template interpolation must converge rapidly without unrolling!
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun L (Int) Bool)
            (assert (L 0))
            (assert (forall ((i Int)) (=> (and (L i) (< i 100000)) (L (+ i 1)))))
            (assert (forall ((i Int)) (=> (and (L i) (or (< i 0) (> i 100000))) false)))
        )", ok, err);
        CHECK(ok);

        auto linfo = LoopDetector::analyze(prob);
        CHECK(linfo.size() == 1);
        CHECK(linfo[0].is_cyclic);

        CegarConfig cfg;
        cfg.use_template_interp = true;
        cfg.max_iterations = 20;
        CegarResult cr = ChcCegar::solve(prob, cfg);
        CHECK(cr.status == LBool::SAT);
        CHECK(cr.refinements <= 10);
        std::string verr;
        CHECK_MSG(ChcVerifier::verify_solution(prob, cr.solution, verr), verr);
    }

    // 2. Two-variable octagon relational invariant (x == y, x >= 0)
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun P (Int Int) Bool)
            (assert (P 0 0))
            (assert (forall ((x Int) (y Int)) (=> (and (P x y) (< x 50000)) (P (+ x 1) (+ y 1)))))
            (assert (forall ((x Int) (y Int)) (=> (and (P x y) (not (= x y))) false)))
        )", ok, err);
        CHECK(ok);
        ChcSolver solver(th);
        ChcSolveResult r = solver.solve_problem(prob);
        CHECK(r.status == LBool::SAT);
        std::string verr;
        CHECK_MSG(ChcVerifier::verify_solution(prob, r.solution, verr), verr);
    }

    std::cout << "[PASS] test_cegar_template_counting_loop_and_octagon\n";
    ++g_passed;
}

void test_theories_lra_euf_arrays_adt() {
    // 1. LRA CHC (Real arithmetic)
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun R (Real) Bool)
            (assert (R 0.0))
            (assert (forall ((x Real)) (=> (and (R x) (< x 10.0)) (R (+ x 0.5)))))
            (assert (forall ((x Real)) (=> (and (R x) (< x 0.0)) false)))
        )", ok, err);
        CHECK(ok);
        ChcSolver solver(th);
        ChcSolveResult r = solver.solve_problem(prob);
        CHECK(r.status == LBool::SAT);
        std::string verr;
        CHECK_MSG(ChcVerifier::verify_solution(prob, r.solution, verr), verr);
    }

    // 2. EUF CHC (uninterpreted functions)
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun f (Int) Int)
            (declare-fun P (Int Int) Bool)
            (assert (forall ((x Int)) (P x x)))
            (assert (forall ((x Int) (y Int)) (=> (P x y) (P (f x) (f y)))))
            (assert (forall ((x Int) (y Int)) (=> (and (P x y) (not (= (f x) (f y)))) false)))
        )", ok, err);
        CHECK(ok);
        ChcSolver solver(th);
        ChcSolveResult r = solver.solve_problem(prob);
        CHECK(r.status == LBool::SAT);
        std::string verr;
        CHECK_MSG(ChcVerifier::verify_solution(prob, r.solution, verr), verr);
    }

    // 3. Array CHC
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun A ((Array Int Int) Int) Bool)
            (assert (forall ((a (Array Int Int))) (=> (= (select a 0) 7) (A a 1))))
            (assert (forall ((a (Array Int Int)) (i Int))
                (=> (and (A a i) (>= i 1)) (A (store a i 99) (+ i 1)))))
            (assert (forall ((a (Array Int Int)) (i Int))
                (=> (and (A a i) (not (= (select a 0) 7))) false)))
        )", ok, err);
        CHECK(ok);
        ChcSolver solver(th);
        ChcSolveResult r = solver.solve_problem(prob);
        CHECK(r.status == LBool::SAT);
        std::string verr;
        CHECK_MSG(ChcVerifier::verify_solution(prob, r.solution, verr), verr);
    }

    // 4. ADT CHC with `_size` invariant
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-datatype IList ((Nil) (Cons (hd Int) (tl IList))))
            (declare-fun App (IList IList IList) Bool)
            (assert (forall ((y IList)) (App Nil y y)))
            (assert (forall ((x IList) (y IList) (r IList) (i Int))
                (=> (App x y r) (App (Cons i x) y (Cons i r)))))
            (assert (forall ((x IList) (y IList) (r IList))
                (=> (and (App x y r) (not (= (+ (_size r) 1) (+ (_size x) (_size y))))) false)))
        )", ok, err);
        CHECK(ok);
        ChcSolver solver(th);
        ChcSolveResult r = solver.solve_problem(prob);
        CHECK(r.status == LBool::SAT);
        std::string verr;
        CHECK_MSG(ChcVerifier::verify_solution(prob, r.solution, verr), verr);
    }

    std::cout << "[PASS] test_theories_lra_euf_arrays_adt\n";
    ++g_passed;
}

void test_bv_chc_word_level_bitwise_and_nonlinear() {
    // 1. 32-bit BV counting loop (100000 iterations) -> SAT with verified pure-BV invariant!
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun Inv ((_ BitVec 32)) Bool)
            (assert (Inv (_ bv0 32)))
            (assert (forall ((x (_ BitVec 32)))
                (=> (and (Inv x) (bvult x (_ bv100000 32))) (Inv (bvadd x (_ bv1 32))))))
            (assert (forall ((x (_ BitVec 32)))
                (=> (and (Inv x) (bvugt x (_ bv100000 32))) false)))
        )", ok, err);
        CHECK(ok);
        ChcSolver solver(th);
        ChcSolveResult r = solver.solve_problem(prob);
        CHECK(r.status == LBool::SAT);
        std::string verr;
        CHECK_MSG(ChcVerifier::verify_solution(prob, r.solution, verr), verr);
        // Ensure back-translated model contains no Int artifacts
        std::string mdl = solver.format_last_model();
        CHECK(mdl.find("(_ BitVec 32)") != std::string::npos);
    }

    // 2. Bitwise CHC(BV) with `bvand` parity mask (safe)
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun Even ((_ BitVec 8)) Bool)
            (assert (forall ((x (_ BitVec 8))) (Even (bvand x (_ bv254 8)))))
            (assert (forall ((x (_ BitVec 8))) (=> (and (Even x) (= (bvand x (_ bv1 8)) (_ bv1 8))) false)))
        )", ok, err);
        CHECK(ok);
        ChcSolver solver(th);
        ChcSolveResult r = solver.solve_problem(prob);
        CHECK(r.status == LBool::SAT);
        std::string verr;
        CHECK_MSG(ChcVerifier::verify_solution(prob, r.solution, verr), verr);
    }

    // 3. Bitwise CHC(BV) unsafe (lazy UF refinement + native BV CEX verification)
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun B ((_ BitVec 8)) Bool)
            (assert (B (_ bv5 8)))
            (assert (forall ((x (_ BitVec 8))) (=> (B x) (B (bvxor x (_ bv3 8))))))
            (assert (forall ((x (_ BitVec 8))) (=> (and (B x) (= x (_ bv6 8))) false)))
        )", ok, err);
        CHECK(ok);
        ChcSolver solver(th);
        solver.params().engine = "cegar";
        ChcSolveResult r = solver.solve_problem(prob);
        CHECK(r.status == LBool::UNSAT);
        std::string verr;
        CHECK_MSG(ChcVerifier::verify_counterexample(prob, r.cex, verr), verr);
    }

    // 4. Signed 32-bit BV nonlinear McCarthy 91
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun mc ((_ BitVec 32) (_ BitVec 32)) Bool)
            (assert (forall ((x (_ BitVec 32)))
                (=> (bvsgt x (_ bv100 32)) (mc x (bvsub x (_ bv10 32))))))
            (assert (forall ((x (_ BitVec 32)) (t (_ BitVec 32)) (r (_ BitVec 32)))
                (=> (and (bvsle x (_ bv100 32)) (mc (bvadd x (_ bv11 32)) t) (mc t r))
                    (mc x r))))
            (assert (forall ((x (_ BitVec 32)) (r (_ BitVec 32)))
                (=> (and (mc x r) (bvsle x (_ bv100 32)) (not (= r (_ bv91 32)))) false)))
        )", ok, err);
        CHECK(ok);
        ChcSolver solver(th);
        ChcSolveResult r = solver.solve_problem(prob);
        CHECK(r.status == LBool::SAT);
        std::string verr;
        CHECK_MSG(ChcVerifier::verify_solution(prob, r.solution, verr), verr);
    }

    std::cout << "[PASS] test_bv_chc_word_level_bitwise_and_nonlinear\n";
    ++g_passed;
}

void test_spacer_pdr_and_portfolio_and_incremental() {
    // 1. Standalone Spacer-PDR on safe & unsafe LIA and nonlinear CHC
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem safe_prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun P (Int) Bool)
            (assert (P 0))
            (assert (forall ((x Int)) (=> (and (P x) (< x 100)) (P (+ x 1)))))
            (assert (forall ((x Int)) (=> (and (P x) (< x 0)) false)))
        )", ok, err);
        CHECK(ok);

        SpacerConfig sc;
        SpacerResult sr = ChcSpacer::solve(safe_prob, sc);
        CHECK(sr.status == LBool::SAT);
        std::string verr;
        CHECK_MSG(ChcVerifier::verify_solution(safe_prob, sr.solution, verr), verr);

        Theory th_u;
        th_u.set_logic(Logics::all_logic());
        ChcProblem unsafe_prob = parse_horn_script(th_u, R"(
            (set-logic HORN)
            (declare-fun P (Int) Bool)
            (assert (P 0))
            (assert (forall ((x Int)) (=> (P x) (P (+ x 2)))))
            (assert (forall ((x Int)) (=> (and (P x) (= x 6)) false)))
        )", ok, err);
        CHECK(ok);
        SpacerResult sr_u = ChcSpacer::solve(unsafe_prob, sc);
        CHECK(sr_u.status == LBool::UNSAT);
        CHECK_MSG(ChcVerifier::verify_counterexample(unsafe_prob, sr_u.cex, verr), verr);
    }

    // 2. Incremental ChcSolver Fixedpoint API (push/pop, register_relation, add_rule, update_rule, query)
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        Sort* is = th.int_sort();
        Sort* i1[1] = {is};
        Sort* i2[2] = {is, is};
        FunctionSymbol* P = th.declare_fun("P", i1, th.bool_sort());
        TermVariable* x = th.create_term_variable("x", is);

        ChcSolver fp(th);
        fp.register_relation(P);
        fp.add_fact(P, std::array<Term*, 1>{th.numeral(0, is)});
        fp.add_rule(th.forall(std::array<TermVariable*, 1>{x},
                              th.mk_implies(th.term(P, x),
                                            th.term(P, th.term(th.get_function("+", i2), x, th.numeral(1, is))))),
                    "step");

        // Query: exists x. P(x) /\ x < 0 => NOT derivable (UNSAT in Fixedpoint polarity!)
        Term* q_neg = th.mk_and(th.term(P, x), th.term(th.get_function("<", i2), x, th.numeral(0, is)));
        CHECK(fp.query(q_neg) == LBool::UNSAT);
        Term* inv = fp.get_cover_delta(-1, P);
        CHECK(inv != nullptr && inv != th.false_term());

        // Push a bad fact P(-5) -> now query IS derivable (SAT in Fixedpoint polarity!)
        fp.push();
        fp.add_fact(P, std::array<Term*, 1>{th.numeral(-5, is)});
        CHECK(fp.query(q_neg) == LBool::SAT);
        fp.pop();

        // After pop, safe again!
        CHECK(fp.query(q_neg) == LBool::UNSAT);
    }

    std::cout << "[PASS] test_spacer_pdr_and_portfolio_and_incremental\n";
    ++g_passed;
}

void test_end_to_end_smtlib2_horn_routing() {
    // 1. Standard `(set-logic HORN)` with `(check-sat)` and `(get-model)`
    std::string out = run_smt2(R"(
        (set-logic HORN)
        (declare-fun Inv (Int) Bool)
        (assert (Inv 0))
        (assert (forall ((x Int)) (=> (Inv x) (Inv (+ x 2)))))
        (assert (forall ((x Int)) (=> (and (Inv x) (< x 0)) false)))
        (check-sat)
        (get-model)
    )");
    CHECK(out.find("sat") != std::string::npos);
    CHECK(out.find("define-fun Inv") != std::string::npos);

    // 2. UNSAT `(set-logic HORN)`
    std::string out_u = run_smt2(R"(
        (set-logic HORN)
        (declare-fun P (Int) Bool)
        (assert (P 0))
        (assert (forall ((x Int)) (=> (P x) (P (+ x 1)))))
        (assert (forall ((x Int)) (=> (and (P x) (= x 3)) false)))
        (check-sat)
    )");
    CHECK(trim(out_u) == "unsat");

    // 3. Engine option override (`:chc.engine spacer`, `:chc.engine portfolio`)
    std::string out_sp = run_smt2(R"(
        (set-option :chc.engine spacer)
        (set-logic HORN)
        (declare-fun Inv (Int) Bool)
        (assert (Inv 10))
        (assert (forall ((x Int)) (=> (Inv x) (Inv (+ x 1)))))
        (assert (forall ((x Int)) (=> (and (Inv x) (< x 5)) false)))
        (check-sat)
    )");
    CHECK(trim(out_sp) == "sat");

    // 4. Degenerate 0-relation `(set-logic HORN)` falls back gracefully to CDCL(T)
    std::string out_deg = run_smt2(R"(
        (set-logic HORN)
        (assert (forall ((x Real)) false))
        (check-sat)
    )");
    CHECK(trim(out_deg) == "unsat");

    // 5. Empty `(set-logic HORN)` -> sat
    std::string out_empty = run_smt2(R"(
        (set-logic HORN)
        (check-sat)
    )");
    CHECK(trim(out_empty) == "sat");

    // 6. Query-free `(set-logic HORN)` with facts -> sat with valid `true` invariant (never `false`!)
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun P (Int) Bool)
            (assert (forall ((x Int)) (P x)))
        )", ok, err);
        CHECK(ok);
        ChcSolver solver(th);
        ChcSolveResult r = solver.solve_problem(prob);
        CHECK(r.status == LBool::SAT);
        std::string verr;
        CHECK_MSG(ChcVerifier::verify_solution(prob, r.solution, verr), verr);
    }

    // 7. Regression tests for review fixes:
    //    - Bool (distinct (P x) true) and unary (+ x)
    //    - Scaled-slope loop (I+1, J+2) in Int & Real (template invariance cost)
    //    - Parity loop (x+2, x == 999999) in BV32 + non-mask bvand(x, 5)
    //    - BV bvsdiv / bvashr / rotate_left / repeat
    //    - SizeArgumentExtender with (= x (cons h t))
    //    - Spacer on uninterpreted sort S (no leaked @uc_ model value)
    //    - ChcVerifier rejects unbound free variable in invariant
    //    - ChcTermTranslator binder cache isolation
    {
        // 7a. Bool distinct & unary plus
        std::string out_dp = run_smt2(R"(
            (set-logic HORN)
            (declare-fun P (Int) Bool)
            (assert (P (+ 0)))
            (assert (forall ((x Int)) (=> (and (P x) (= x 1)) (distinct (P x) true))))
            (check-sat)
        )");
        CHECK(trim(out_dp) == "sat");

        // 7b. Scaled-slope Int loop (I+1, J+2) -> 2*I - J = 0
        {
            Theory th;
            th.set_logic(Logics::all_logic());
            bool ok = false;
            std::string err;
            ChcProblem prob = parse_horn_script(th, R"(
                (set-logic HORN)
                (declare-fun inv (Int Int) Bool)
                (assert (inv 0 0))
                (assert (forall ((I Int) (J Int)) (or (> I 1000) (not (inv I J)) (inv (+ I 1) (+ J 2)))))
                (assert (forall ((I Int) (J Int)) (=> (inv I J) (<= J 3000))))
            )", ok, err);
            CHECK(ok);
            ChcSolver solver(th);
            ChcSolveResult r = solver.solve_problem(prob);
            CHECK(r.status == LBool::SAT);
            std::string verr;
            CHECK_MSG(ChcVerifier::verify_solution(prob, r.solution, verr), verr);
        }

        // 7c. Scaled-slope Real loop (I+1.0, J+2.0) -> 2*I - J = 0
        {
            Theory th;
            th.set_logic(Logics::all_logic());
            bool ok = false;
            std::string err;
            ChcProblem prob = parse_horn_script(th, R"(
                (set-logic HORN)
                (declare-fun inv (Real Real) Bool)
                (assert (inv 0.0 0.0))
                (assert (forall ((I Real) (J Real)) (or (> I 1000.0) (not (inv I J)) (inv (+ I 1.0) (+ J 2.0)))))
                (assert (forall ((I Real) (J Real)) (=> (inv I J) (<= J 3000.0))))
            )", ok, err);
            CHECK(ok);
            ChcSolver solver(th);
            ChcSolveResult r = solver.solve_problem(prob);
            CHECK(r.status == LBool::SAT);
            std::string verr;
            CHECK_MSG(ChcVerifier::verify_solution(prob, r.solution, verr), verr);
        }

        // 7d. BV32 non-mask bvand(x, 5), bvsdiv, bvashr, rotate_left
        {
            Theory th;
            th.set_logic(Logics::all_logic());
            bool ok = false;
            std::string err;
            ChcProblem prob = parse_horn_script(th, R"(
                (set-logic HORN)
                (declare-fun P ((_ BitVec 32)) Bool)
                (assert (P (_ bv0 32)))
                (assert (forall ((x (_ BitVec 32)))
                    (=> (and (P x) (bvult x (_ bv100 32))) (P (bvadd x (_ bv2 32))))))
                (assert (forall ((x (_ BitVec 32)))
                    (=> (and (P x) (= (bvand x (_ bv5 32)) (_ bv1 32))) false)))
            )", ok, err);
            CHECK(ok);
            ChcSolver solver(th);
            ChcSolveResult r = solver.solve_problem(prob);
            CHECK(r.status == LBool::SAT);
            std::string verr;
            CHECK_MSG(ChcVerifier::verify_solution(prob, r.solution, verr), verr);
        }
        {
            Theory th;
            th.set_logic(Logics::all_logic());
            bool ok = false;
            std::string err;
            ChcProblem prob = parse_horn_script(th, R"(
                (set-logic HORN)
                (declare-fun P ((_ BitVec 32)) Bool)
                (assert (forall ((x (_ BitVec 32))) (=> (bvsge x (_ bv0 32)) (P x))))
                (assert (forall ((x (_ BitVec 32))) (=> (P x) (P (bvsdiv x (_ bv2 32))))))
                (assert (forall ((x (_ BitVec 32))) (=> (P x) (P (bvashr x (_ bv1 32))))))
                (assert (forall ((x (_ BitVec 32))) (=> (and (P x) (bvslt x (_ bv0 32))) false)))
            )", ok, err);
            CHECK(ok);
            ChcSolver solver(th);
            ChcSolveResult r = solver.solve_problem(prob);
            CHECK(r.status == LBool::SAT);
            std::string verr;
            CHECK_MSG(ChcVerifier::verify_solution(prob, r.solution, verr), verr);
        }

        // 7e. SizeArgumentExtender with (= x (cons h t))
        {
            Theory th;
            th.set_logic(Logics::all_logic());
            bool ok = false;
            std::string err;
            ChcProblem prob = parse_horn_script(th, R"(
                (set-logic HORN)
                (declare-datatypes ((IList 0)) (((nil) (cons (head Int) (tail IList)))))
                (declare-fun P (IList) Bool)
                (assert (P nil))
                (assert (forall ((t IList) (h Int) (x IList)) (=> (and (P t) (= x (cons h t))) (P x))))
                (assert (forall ((x IList) (t IList) (h Int))
                    (=> (and (P x) (= x (cons h t)) (distinct (_size x) (+ 1 (_size t)))) false)))
            )", ok, err);
            CHECK(ok);
            ChcSolver solver(th);
            ChcSolveResult r = solver.solve_problem(prob);
            CHECK(r.status == LBool::SAT);
            std::string verr;
            CHECK_MSG(ChcVerifier::verify_solution(prob, r.solution, verr), verr);
        }

        // 7f. Spacer on uninterpreted sort S (no leaked model value!)
        {
            Theory th;
            th.set_logic(Logics::all_logic());
            bool ok = false;
            std::string err;
            ChcProblem prob = parse_horn_script(th, R"(
                (set-logic HORN)
                (declare-sort S 0)
                (declare-fun c () S)
                (declare-fun P (S) Bool)
                (assert (P c))
                (assert (forall ((x S)) (=> (P x) (P x))))
                (assert (forall ((x S)) (=> (and (P x) (distinct x c)) false)))
            )", ok, err);
            CHECK(ok);
            ChcSolver solver(th);
            solver.params().engine = "spacer";
            solver.params().preprocess = false;
            ChcSolveResult r = solver.solve_problem(prob);
            CHECK(r.status == LBool::SAT);
            std::string verr;
            CHECK_MSG(ChcVerifier::verify_solution(prob, r.solution, verr), verr);
        }

        // 7g. ChcVerifier rejects unbound free variable in invariant
        {
            Theory th;
            th.set_logic(Logics::all_logic());
            bool ok = false;
            std::string err;
            ChcProblem prob = parse_horn_script(th, R"(
                (set-logic HORN)
                (declare-fun P (Int) Bool)
                (assert (P 0))
                (assert (forall ((x Int)) (=> (and (P x) (< x 0)) false)))
            )", ok, err);
            CHECK(ok);
            ChcSolution bad_sol;
            TermVariable* leaked = th.create_fresh_term_variable("leaked", th.int_sort());
            bad_sol.set(0, prob.rels[0].fn, prob.rels[0].canonical_params,
                        th.mk_eq(prob.rels[0].canonical_params[0], leaked));
            std::string verr;
            CHECK(!ChcVerifier::verify_solution(prob, bad_sol, verr));
        }

        // 7h. ChcTermTranslator binder cache isolation
        {
            Theory src(Logics::all_logic()), dst(Logics::all_logic());
            TermVariable* x = src.create_term_variable("x", src.int_sort());
            Term* eq = src.mk_eq(x, src.numeral(0, src.int_sort()));
            Term* q = src.forall(std::array<TermVariable*, 1>{x}, eq);
            ChcTermTranslator tr(src, dst);
            FunctionSymbol* sk = dst.declare_fun("sk_x", {}, dst.int_sort());
            tr.bind_var(x, dst.term(sk));
            Term* dq = tr.translate_term(q);
            Term* deq = tr.translate_term(eq);
            CHECK(dq->is_quantified() && dq->as_quant()->subformula() != deq);
            CHECK(deq->free_vars().empty());
        }
    }

    std::cout << "[PASS] test_end_to_end_smtlib2_horn_routing\n";
    ++g_passed;
}

// =========================================================================
// E1 Tests: Whole-Tree Joint Template Interpolation, Karr Affine Analysis,
//           3-Variable Relational Templates, and Vacuous Quantifier Peeling
// =========================================================================

void test_e1_karr_affine_preanalysis_and_export() {
    // 1. Self-loop exact affine subspace: (0, 0, 5) with (x+1, y+2, z) -> 2*x - y = 0 and z = 5
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun Inv (Int Int Int) Bool)
            (assert (Inv 0 0 5))
            (assert (forall ((x Int) (y Int) (z Int))
                (=> (Inv x y z) (Inv (+ x 1) (+ y 2) z))))
            (assert (forall ((x Int) (y Int) (z Int))
                (=> (and (Inv x y z) (distinct (+ (* 2 x) z) (+ y 5))) false)))
        )", ok, err);
        CHECK_MSG(ok, err);

        auto invs = KarrAffineAnalyzer::analyze(prob);
        CHECK(invs.size() == 1);
        CHECK(invs[0].reachable);
        CHECK(invs[0].equalities.size() == 2);

        // Verify exported invariants satisfy Spacer and CEGAR soundness
        auto exported = KarrAffineAnalyzer::export_invariants(prob, invs);
        CHECK(exported[0].size() == 2);

        SpacerConfig sc;
        sc.initial_lemmas = exported;
        SpacerResult sr = ChcSpacer::solve(prob, sc);
        CHECK(sr.status == LBool::SAT);
        std::string verr;
        CHECK_MSG(ChcVerifier::verify_solution(prob, sr.solution, verr), verr);

        CegarConfig cc;
        cc.initial_preds = exported;
        CegarResult cr = ChcCegar::solve(prob, cc);
        CHECK(cr.status == LBool::SAT);
        CHECK_MSG(ChcVerifier::verify_solution(prob, cr.solution, verr), verr);
    }

    // 2. Multi-relation SCC (2-phase increment then decrement loop, Cousot pattern)
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun L1a (Int Int) Bool)
            (declare-fun L1b (Int Int) Bool)
            (declare-fun L2a (Int Int) Bool)
            (declare-fun L2b (Int Int) Bool)
            (assert (L1a 0 0))
            (assert (forall ((x Int) (y Int)) (=> (L1a x y) (L1b (+ x 1) y))))
            (assert (forall ((x Int) (y Int)) (=> (L1b x y) (L1a x (+ y 1)))))
            (assert (forall ((x Int) (y Int)) (=> (L1a x y) (L2a x y))))
            (assert (forall ((x Int) (y Int)) (=> (and (L2a x y) (> y 0)) (L2b (- x 1) y))))
            (assert (forall ((x Int) (y Int)) (=> (L2b x y) (L2a x (- y 1)))))
            (assert (forall ((x Int) (y Int)) (=> (and (L2a x y) (<= y 0) (distinct x 0)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);

        auto invs = KarrAffineAnalyzer::analyze(prob);
        CHECK(invs.size() == 4);
        for (const auto& ri : invs) {
            CHECK(ri.reachable);
            CHECK(ri.equalities.size() == 1);
        }

        ChcSolver solver(th);
        ChcSolveResult r = solver.solve_problem(prob);
        CHECK(r.status == LBool::SAT);
        std::string verr;
        CHECK_MSG(ChcVerifier::verify_solution(prob, r.solution, verr), verr);
    }

    // 3. Unreachable relation + nonlinear opaque coordinate soundness
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun P (Int Int Int) Bool)
            (declare-fun Dead (Int) Bool)
            (assert (P 0 0 1))
            (assert (forall ((x Int) (y Int) (z Int))
                (=> (P x y z) (P (+ x 1) (+ y 1) (* x z)))))
            (assert (forall ((x Int)) (=> (Dead x) (Dead (+ x 1)))))
            (assert (forall ((x Int) (y Int) (z Int))
                (=> (and (P x y z) (distinct x y)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);

        auto invs = KarrAffineAnalyzer::analyze(prob);
        auto pid = prob.find_rel(prob.rels[0].fn);
        CHECK(pid.has_value());
        uint32_t p_idx = (prob.rels[0].name == "P") ? 0u : 1u;
        uint32_t d_idx = 1u - p_idx;
        CHECK(invs[p_idx].reachable);
        CHECK(invs[p_idx].equalities.size() == 1); // x = y kept; nonlinear z soundly dropped
        CHECK(!invs[d_idx].reachable);

        auto exp_with_dead = KarrAffineAnalyzer::export_invariants(prob, invs, true);
        CHECK(exp_with_dead[d_idx].size() == 1 && exp_with_dead[d_idx][0] == th.false_term());

        ChcSolver solver(th);
        ChcSolveResult r = solver.solve_problem(prob);
        CHECK(r.status == LBool::SAT);
        std::string verr;
        CHECK_MSG(ChcVerifier::verify_solution(prob, r.solution, verr), verr);
    }

    // 4. Real-sort affine invariant (0.0, 1.0) with (+0.5, +1.0) -> 2*x - y = -1
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun R (Real Real) Bool)
            (assert (R 0.0 1.0))
            (assert (forall ((x Real) (y Real))
                (=> (R x y) (R (+ x 0.5) (+ y 1.0)))))
            (assert (forall ((x Real) (y Real))
                (=> (and (R x y) (distinct (- (* 2.0 x) y) (- 1.0))) false)))
        )", ok, err);
        CHECK_MSG(ok, err);

        auto invs = KarrAffineAnalyzer::analyze(prob);
        CHECK(invs.size() == 1 && invs[0].reachable && invs[0].equalities.size() == 1);
        ChcSolver solver(th);
        ChcSolveResult r = solver.solve_problem(prob);
        CHECK(r.status == LBool::SAT);
        std::string verr;
        CHECK_MSG(ChcVerifier::verify_solution(prob, r.solution, verr), verr);
    }

    // 5. INT64_MIN boundary safety (no signed-overflow UB in std::abs / std::gcd; respects kMaxCoeff)
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun P (Int Int) Bool)
            (assert (P 0 (- 9223372036854775808)))
            (assert (forall ((x Int) (y Int))
                (=> (P x y) (P (+ x (- 9223372036854775808)) y))))
            (assert (forall ((x Int) (y Int))
                (=> (and (P x y) (> y 0)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);

        // Must skip emitting INT64_MIN equality (> kMaxCoeff) and trigger zero UBSan errors
        auto invs = KarrAffineAnalyzer::analyze(prob);
        CHECK(invs.size() == 1 && invs[0].reachable);
        CHECK(invs[0].equalities.empty());

        auto li = LoopDetector::analyze(prob);
        auto tpls = AbstractionBuilder::build(prob, li, invs);
        CHECK(tpls.size() == 1);
    }

    std::cout << "[PASS] test_e1_karr_affine_preanalysis_and_export\n";
    ++g_passed;
}

void test_e1_three_var_templates_and_loop_scoring() {
    // 1. Verify AbstractionBuilder generates 3-variable relational templates with lower cost
    //    than drifting single-variable loop counters.
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun Loop (Int Int Int) Bool)
            (assert (forall ((a Int) (b Int) (c Int))
                (=> (and (>= a 0) (= c (+ a b))) (Loop a b c))))
            (assert (forall ((a Int) (b Int) (c Int))
                (=> (and (Loop a b c) (< a 1000)) (Loop (+ a 1) (+ b 1) (+ c 2)))))
            (assert (forall ((a Int) (b Int) (c Int))
                (=> (and (Loop a b c) (distinct (+ a b) c)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);

        auto li = LoopDetector::analyze(prob);
        auto tpls = AbstractionBuilder::build(prob, li);
        CHECK(tpls.size() == 1);
        bool has_3var_low_cost = false;
        uint32_t single_mod_cost = 0;
        for (const NumericTemplate& nt : tpls[0].numeric) {
            if (nt.expr->free_vars().size() == 3 && nt.cost <= 2u) {
                has_3var_low_cost = true;
            }
            if (nt.expr->is_variable() && nt.expr == prob.rels[0].canonical_params[0]) {
                single_mod_cost = nt.cost;
            }
        }
        CHECK(has_3var_low_cost);
        CHECK(single_mod_cost >= 4u);

        ChcSolver solver(th);
        solver.params().engine = "cegar";
        solver.params().preprocess = false;
        ChcSolveResult r = solver.solve_problem(prob);
        CHECK(r.status == LBool::SAT);
        std::string verr;
        CHECK_MSG(ChcVerifier::verify_solution(prob, r.solution, verr), verr);
    }

    // 2. Palindrome-style 3-variable recursive invariant: 2*d + lo - hi <= 3
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun Pal (Int Int Int) Bool)
            (assert (forall ((lo Int) (hi Int))
                (=> (and (>= lo 0) (>= hi 0) (>= lo hi) (<= (- lo hi) 1))
                    (Pal lo hi 1))))
            (assert (forall ((lo Int) (hi Int) (d Int))
                (=> (and (>= lo 0) (< lo hi) (Pal (+ lo 1) (- hi 1) d))
                    (Pal lo hi (+ d 1)))))
            (assert (forall ((lo Int) (hi Int) (d Int))
                (=> (and (Pal lo hi d) (> d (+ 2 (div (- hi lo) 2)))) false)))
        )", ok, err);
        CHECK_MSG(ok, err);

        ChcSolver solver(th);
        solver.params().engine = "cegar";
        ChcSolveResult r = solver.solve_problem(prob);
        CHECK(r.status == LBool::SAT);
        std::string verr;
        CHECK_MSG(ChcVerifier::verify_solution(prob, r.solution, verr), verr);
    }

    // 3. Conditional 3-variable relational equivalence (`n1 = n2 => r1 + s2 - r2 = 0`)
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun EqRec (Int Int Int Int Int) Bool)
            (assert (forall ((n1 Int) (n2 Int) (s2 Int))
                (=> (and (<= n1 0) (<= n2 0)) (EqRec n1 0 n2 s2 s2))))
            (assert (forall ((n1 Int) (r1 Int) (n2 Int) (s2 Int) (r2 Int))
                (=> (and (> n1 0) (> n2 0)
                         (EqRec (- n1 1) r1 (- n2 1) (+ n2 s2) r2))
                    (EqRec n1 (+ n1 r1) n2 s2 r2))))
            (assert (forall ((n1 Int) (r1 Int) (n2 Int) (r2 Int))
                (=> (and (= n1 n2) (EqRec n1 r1 n2 0 r2) (distinct r1 r2)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);

        ChcSolver solver(th);
        solver.params().engine = "cegar";
        ChcSolveResult r = solver.solve_problem(prob);
        CHECK(r.status == LBool::SAT);
        std::string verr;
        CHECK_MSG(ChcVerifier::verify_solution(prob, r.solution, verr), verr);
    }

    // 4. Positive-scaling Real loop (`x' = x / 2` from `1.0`, safe against `0.0`)
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun I (Real) Bool)
            (assert (I 1.0))
            (assert (forall ((x Real)) (=> (I x) (I (/ x 2.0)))))
            (assert (not (I 0.0)))
        )", ok, err);
        CHECK_MSG(ok, err);

        ChcSolver solver(th);
        solver.params().engine = "cegar";
        ChcSolveResult r = solver.solve_problem(prob);
        CHECK(r.status == LBool::SAT);
        std::string verr;
        CHECK_MSG(ChcVerifier::verify_solution(prob, r.solution, verr), verr);
    }

    std::cout << "[PASS] test_e1_three_var_templates_and_loop_scoring\n";
    ++g_passed;
}

void test_e1_whole_tree_joint_template_interp_and_parser() {
    // 1. Direct test of TemplateInterpolator::interpolate_tree_joint over a 3-step unrolled loop tree
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun Inv (Int Int) Bool)
            (assert (Inv 0 0))
            (assert (forall ((x Int) (y Int)) (=> (Inv x y) (Inv (+ x 1) (+ y 1)))))
            (assert (forall ((x Int) (y Int)) (=> (and (Inv x y) (distinct x y)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        CHECK(prob.clauses.size() == 3);

        // Build CEX DAG: fact (0) -> step (1) -> step (1) -> query (2)
        CexDag dag;
        dag.nodes.push_back(CexDagNode{0u, {}});
        dag.nodes.push_back(CexDagNode{1u, {0u}});
        dag.nodes.push_back(CexDagNode{1u, {1u}});
        dag.nodes.push_back(CexDagNode{2u, {2u}});
        dag.root = 3u;

        ExpandedCexTree tree;
        CHECK(ChcTreeInterpolator::cex_guided_expansion(prob, dag, tree));
        CHECK(tree.nodes.size() == 4);

        auto li = LoopDetector::analyze(prob);
        auto tpls = AbstractionBuilder::build(prob, li);
        TemplateInterpolator ti(prob, li, tpls);
        TemplateInterpStats st;
        TreeInterpResult ir = ti.interpolate_tree_joint(tree, nullptr, &st);
        CHECK(ir.status == TreeInterpStatus::Interpolated);
        CHECK(st.joint_tree_successes == 1u);
        CHECK(ir.node_interpolants.size() == 3);

        // Verify shared invariant selection & tree-inductiveness on every node
        const auto& cparams = prob.rels[0].canonical_params;
        std::unordered_set<TermVariable*> allowed(cparams.begin(), cparams.end());
        for (const auto& [rid, itp] : ir.node_interpolants) {
            CHECK(rid == 0u);
            CHECK(itp != nullptr);
            CHECK(ChcTreeInterpolator::is_pure_over(itp, allowed));
        }
        // All 3 unrolled nodes should agree on the same shared low-cost relational invariant!
        CHECK(ir.node_interpolants[0].second == ir.node_interpolants[1].second);
        CHECK(ir.node_interpolants[1].second == ir.node_interpolants[2].second);

        // Verify inductive soundness of the synthesized invariant across the full problem
        ChcSolution sol;
        sol.set(0u, prob.rels[0].fn, prob.rels[0].canonical_params, ir.node_interpolants[0].second);
        std::string verr;
        CHECK_MSG(ChcVerifier::verify_solution(prob, sol, verr), verr);
    }

    // 2. Plain tree-interpolation fallback preserved when non-template array interpolants are required
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun AInv ((Array Int Int) Int) Bool)
            (assert (forall ((a (Array Int Int)) (i Int))
                (=> (= (select a i) 42) (AInv a i))))
            (assert (forall ((a (Array Int Int)) (i Int))
                (=> (AInv a i) (AInv (store a (+ i 1) 7) i))))
            (assert (forall ((a (Array Int Int)) (i Int))
                (=> (and (AInv a i) (distinct (select a i) 42)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);

        ChcSolver solver(th);
        solver.params().engine = "cegar";
        solver.params().template_interp = true;
        ChcSolveResult r = solver.solve_problem(prob);
        CHECK(r.status == LBool::SAT);
        std::string verr;
        CHECK_MSG(ChcVerifier::verify_solution(prob, r.solution, verr), verr);
    }

    // 3. ChcParser peels vacuous universal tautologies without dropping genuine quantified axioms
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun P (Int) Bool)
            (assert (forall ((x Int)) (=> (and (= x 1) true) true)))
            (assert (not (exists ((x Int)) (and (= x 2) false))))
            (assert (P 0))
            (assert (forall ((x Int)) (=> (P x) (P (+ x 1)))))
            (assert (forall ((x Int)) (=> (and (P x) (< x 0)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        CHECK(!prob.has_quantifiers_in_constraints());

        ChcSolver solver(th);
        ChcSolveResult r = solver.solve_problem(prob);
        CHECK(r.status == LBool::SAT);
        std::string verr;
        CHECK_MSG(ChcVerifier::verify_solution(prob, r.solution, verr), verr);
    }
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun f (Int) Int)
            (declare-fun P (Int) Bool)
            (assert (forall ((x Int)) (= (f x) (+ x 1))))
            (assert (P 0))
            (assert (forall ((x Int)) (=> (and (P x) (< x 0)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        // Genuine non-tautological quantified background axiom MUST remain flagged as quantified!
        CHECK(prob.has_quantifiers_in_constraints());
    }

    std::cout << "[PASS] test_e1_whole_tree_joint_template_interp_and_parser\n";
    ++g_passed;
}

// =========================================================================
// E2 + E3 Tests: Disjunctive CEGAR / Multi-CEX Joint Refinement,
//                Incremental ARG Local Invalidation, and Loop Acceleration
// =========================================================================

void test_e2a_disjunctive_cegar_and_multi_cex_refinement() {
    // 1. Multi-CEX joint interpolation: shared relation across two alternating paths
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun P (Int Int) Bool)
            (assert (P 0 0))
            (assert (P 5 5))
            (assert (forall ((x Int) (y Int)) (=> (and (P x y) (< x y)) false)))
            (assert (forall ((x Int) (y Int)) (=> (and (P x y) (> x y)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        CHECK(prob.clauses.size() == 4);

        // Two individually spurious CEX DAGs: Fact0 -> Query0 and Fact1 -> Query1
        CexDag dag1;
        dag1.nodes.push_back(CexDagNode{0, {}});
        dag1.nodes.push_back(CexDagNode{2, {0}});
        dag1.root = 1;

        CexDag dag2;
        dag2.nodes.push_back(CexDagNode{1, {}});
        dag2.nodes.push_back(CexDagNode{3, {0}});
        dag2.root = 1;

        std::vector<CexDag> batch{dag1, dag2};
        MultiCexInterpResult mir = ChcTreeInterpolator::interpolate_multi(prob, batch);
        CHECK(mir.status == TreeInterpStatus::Interpolated);
        CHECK(!mir.joint_interpolants.empty());

        // Verify the joint interpolant separates BOTH facts from BOTH queries simultaneously!
        Term* jitp = mir.joint_interpolants[0].second;
        CHECK(jitp != nullptr);
        const auto& cp = prob.rels[0].canonical_params;
        std::unordered_set<TermVariable*> allowed(cp.begin(), cp.end());
        CHECK(ChcTreeInterpolator::is_pure_over(jitp, allowed));

        ChcSolution sol;
        sol.set(0, prob.rels[0].fn, cp, jitp);
        std::string verr;
        CHECK_MSG(ChcVerifier::verify_solution(prob, sol, verr),
                  "Joint multi-CEX interpolant should satisfy all 4 clauses: " + verr);
    }

    // 2. Cross-CEX splicing detects genuine RealCex from two individually spurious DAGs!
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun P (Int) Bool)
            (assert (P 0))
            (assert (P 1))
            (assert (forall ((x Int)) (=> (and (P x) (= x 1)) false)))
            (assert (forall ((x Int)) (=> (and (P x) (= x 0)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);

        // dag1: P(0) -> (x = 1 => false) [spurious!]
        CexDag dag1;
        dag1.nodes.push_back(CexDagNode{0, {}});
        dag1.nodes.push_back(CexDagNode{2, {0}});
        dag1.root = 1;
        // dag2: P(1) -> (x = 0 => false) [spurious!]
        CexDag dag2;
        dag2.nodes.push_back(CexDagNode{1, {}});
        dag2.nodes.push_back(CexDagNode{3, {0}});
        dag2.root = 1;

        std::vector<CexDag> batch{dag1, dag2};
        MultiCexInterpResult mir = ChcTreeInterpolator::interpolate_multi(prob, batch);
        CHECK(mir.status == TreeInterpStatus::RealCex);
        std::string verr;
        CHECK_MSG(ChcVerifier::verify_counterexample(prob, mir.cex, verr),
                  "Cross-spliced RealCex must verify: " + verr);
    }

    // 3. Disjunctive binary cut interpolant on explicitly disjunctive A and B
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        Sort* is = th.int_sort();
        TermVariable* x = th.create_term_variable("x", is);
        TermVariable* z = th.create_term_variable("z", is);
        Term* a = th.mk_or(
            th.mk_and(th.mk_eq(x, th.numeral(0, is)), th.mk_eq(z, th.numeral(1, is))),
            th.mk_and(th.mk_eq(x, th.numeral(2, is)), th.mk_eq(z, th.numeral(3, is))));
        Term* b = th.mk_or(th.mk_eq(x, th.numeral(1, is)), th.mk_eq(x, th.numeral(3, is)));
        std::vector<TermVariable*> iface{x};
        Term* itp = ChcTreeInterpolator::compute_disjunctive_cut_interpolant(th, a, b, iface);
        CHECK(itp != nullptr);
        std::unordered_set<TermVariable*> allowed{x};
        CHECK(ChcTreeInterpolator::is_pure_over(itp, allowed));
        ChcWorkerSolver w1(th);
        w1.assert_formula(a);
        w1.assert_formula(th.mk_not(itp));
        CHECK(w1.check_sat() == LBool::UNSAT);
        ChcWorkerSolver w2(th);
        w2.assert_formula(itp);
        w2.assert_formula(b);
        CHECK(w2.check_sat() == LBool::UNSAT);

        // Soundness regression: SAT (A /\ B) with existential local var projecting to `true`
        // must NEVER return an invalid `true` interpolant from the MBP fallback!
        Sort* i2[2] = {is, is};
        Term* sat_a = th.term(th.get_function(">=", i2), z, th.numeral(0, is));
        Term* sat_b = th.term(th.get_function("<=", i2), x, th.numeral(5, is));
        Term* bad_itp = ChcTreeInterpolator::compute_binary_cut_interpolant(th, sat_a, sat_b, iface);
        CHECK(bad_itp == nullptr);
    }

    // 4. Bounded disjunctive abstract states in ChcCegar break Cartesian precision loss!
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun P (Int) Bool)
            (assert (forall ((x Int)) (=> (or (<= x 0) (>= x 10)) (P x))))
            (assert (forall ((x Int) (y Int))
                (=> (and (P x) (or (and (<= x 0) (= y (- x 1)))
                                   (and (>= x 10) (= y (+ x 1)))))
                    (P y))))
            (assert (forall ((x Int)) (=> (and (P x) (= x 5)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);

        Sort* is = th.int_sort();
        Sort* i2[2] = {is, is};
        TermVariable* p0 = prob.rels[0].canonical_params[0];
        Term* le0 = th.term(th.get_function("<=", i2), p0, th.numeral(0, is));
        Term* ge10 = th.term(th.get_function(">=", i2), p0, th.numeral(10, is));

        CegarConfig cfg;
        cfg.use_template_interp = false;
        cfg.use_interval_mining = false;
        cfg.use_loop_acceleration = false;
        cfg.force_disjunctive_abstraction = true;
        cfg.initial_preds[0] = {le0, ge10};

        CegarResult cr = ChcCegar::solve(prob, cfg);
        CHECK(cr.status == LBool::SAT);
        CHECK(cr.disjunctive_splits >= 1);
        std::string verr;
        CHECK_MSG(ChcVerifier::verify_solution(prob, cr.solution, verr),
                  "Disjunctive CEGAR solution must verify: " + verr);
    }

    std::cout << "[PASS] test_e2a_disjunctive_cegar_and_multi_cex_refinement\n";
    ++g_passed;
}

void test_e2b_incremental_arg_local_invalidation() {
    // 1. Disconnected unaffected subgraph U0 -> U1 -> U2 survives refinements in R0 -> R1!
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun U0 (Int) Bool)
            (declare-fun U1 (Int) Bool)
            (declare-fun U2 (Int) Bool)
            (declare-fun R0 (Int Int) Bool)
            (declare-fun R1 (Int Int) Bool)
            (assert (U0 0))
            (assert (forall ((a Int)) (=> (U0 a) (U1 (+ a 1)))))
            (assert (forall ((a Int)) (=> (U1 a) (U2 (+ a 2)))))
            (assert (R0 0 0))
            (assert (forall ((x Int) (y Int)) (=> (and (R0 x y) (< x 5)) (R0 (+ x 1) (+ y 1)))))
            (assert (forall ((x Int) (y Int)) (=> (R0 x y) (R1 x y))))
            (assert (forall ((x Int) (y Int)) (=> (and (R1 x y) (distinct x y)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);

        CegarConfig inc_cfg;
        inc_cfg.use_incremental_arg = true;
        inc_cfg.use_interval_mining = false;
        inc_cfg.use_loop_acceleration = false;
        CegarResult inc_res = ChcCegar::solve(prob, inc_cfg);
        CHECK(inc_res.status == LBool::SAT);
        CHECK(inc_res.incremental_invalidations >= 1);
        CHECK(inc_res.states_preserved > 0);
        std::string verr;
        CHECK_MSG(ChcVerifier::verify_solution(prob, inc_res.solution, verr), verr);

        CegarConfig full_cfg = inc_cfg;
        full_cfg.use_incremental_arg = false;
        CegarResult full_res = ChcCegar::solve(prob, full_cfg);
        CHECK(full_res.status == LBool::SAT);
        CHECK(inc_res.states_explored <= full_res.states_explored);
    }

    // 2. Forward-subsumed edge soundness under local invalidation (must never drop Fact 2!)
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun P (Int) Bool)
            (assert (P 0))
            (assert (P 1))
            (assert (forall ((x Int)) (=> (and (P x) (= x 1)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);

        CegarConfig cfg;
        cfg.use_incremental_arg = true;
        cfg.use_interval_mining = false;
        cfg.use_loop_acceleration = false;
        CegarResult cr = ChcCegar::solve(prob, cfg);
        CHECK(cr.status == LBool::UNSAT);
        std::string verr;
        CHECK_MSG(ChcVerifier::verify_counterexample(prob, cr.cex, verr), verr);
    }

    // 3. Backward-subsumed cyclic intermediate state soundness (P -> Q -> P cycle)
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun P (Int) Bool)
            (declare-fun Q (Int) Bool)
            (assert (P 0))
            (assert (forall ((x Int)) (=> (and (P x) (< x 3)) (Q (+ x 1)))))
            (assert (forall ((x Int)) (=> (Q x) (P x))))
            (assert (forall ((x Int)) (=> (and (P x) (> x 5)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);

        CegarConfig cfg;
        cfg.use_incremental_arg = true;
        cfg.use_interval_mining = false;
        cfg.use_loop_acceleration = false;
        CegarResult cr = ChcCegar::solve(prob, cfg);
        CHECK(cr.status == LBool::SAT);
        std::string verr;
        CHECK_MSG(ChcVerifier::verify_solution(prob, cr.solution, verr), verr);
    }

    std::cout << "[PASS] test_e2b_incremental_arg_local_invalidation\n";
    ++g_passed;
}

void test_e3_linear_loop_acceleration_and_soundness() {
    // 1. Deep 500-iteration linear counting loop UNSAT solved in <10 refinements + exact CEX expansion
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun L (Int) Bool)
            (assert (L 0))
            (assert (forall ((x Int)) (=> (and (L x) (< x 500)) (L (+ x 1)))))
            (assert (forall ((x Int)) (=> (and (L x) (= x 500)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);

        AccelResult acc = ChcAccelerator::accelerate(prob);
        CHECK(acc.num_accelerated == 1);

        CegarConfig cfg;
        cfg.use_loop_acceleration = true;
        CegarResult cr = ChcCegar::solve(prob, cfg);
        CHECK(cr.status == LBool::UNSAT);
        CHECK(cr.accel_clauses_added == 1);
        std::string verr;
        CHECK_MSG(ChcVerifier::verify_counterexample(prob, cr.cex, verr),
                  "Expanded 500-step accelerated CEX must verify on original clauses: " + verr);
    }

    // 2. Coupled 2-variable linear loop SAT (x += 2, y += 1, y < n)
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun Inv (Int Int Int) Bool)
            (assert (forall ((n Int)) (=> (>= n 0) (Inv 0 0 n))))
            (assert (forall ((x Int) (y Int) (n Int))
                (=> (and (Inv x y n) (< y n)) (Inv (+ x 2) (+ y 1) n))))
            (assert (forall ((x Int) (y Int) (n Int))
                (=> (and (Inv x y n) (> x (* 2 n))) false)))
        )", ok, err);
        CHECK_MSG(ok, err);

        CegarConfig cfg;
        cfg.use_loop_acceleration = true;
        cfg.use_template_interp = false; // prove acceleration alone finds relational invariant!
        CegarResult cr = ChcCegar::solve(prob, cfg);
        CHECK(cr.status == LBool::SAT);
        CHECK(cr.accel_clauses_added >= 1);
        std::string verr;
        CHECK_MSG(ChcVerifier::verify_solution(prob, cr.solution, verr), verr);
    }

    // 3. 2-step linear cycle composition (P -> Q -> P, total step +3, 100 repetitions UNSAT)
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun P (Int) Bool)
            (declare-fun Q (Int) Bool)
            (assert (P 0))
            (assert (forall ((x Int)) (=> (and (P x) (< x 300)) (Q (+ x 1)))))
            (assert (forall ((y Int)) (=> (Q y) (P (+ y 2)))))
            (assert (forall ((x Int)) (=> (and (P x) (= x 300)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);

        AccelResult acc = ChcAccelerator::accelerate(prob);
        CHECK(acc.num_accelerated >= 1);

        CegarConfig cfg;
        cfg.use_loop_acceleration = true;
        CegarResult cr = ChcCegar::solve(prob, cfg);
        CHECK(cr.status == LBool::UNSAT);
        std::string verr;
        CHECK_MSG(ChcVerifier::verify_counterexample(prob, cr.cex, verr),
                  "Expanded 2-step cycle CEX must verify on original clauses: " + verr);
    }

    // 4. Adversarial soundness: non-convex disequality guard `x != 5` MUST NOT jump over 5!
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun P (Int) Bool)
            (assert (P 0))
            (assert (forall ((x Int)) (=> (and (P x) (distinct x 5)) (P (+ x 1)))))
            (assert (forall ((x Int)) (=> (and (P x) (= x 6)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);

        AccelResult acc = ChcAccelerator::accelerate(prob);
        CHECK(acc.num_accelerated == 0);

        CegarConfig cfg;
        cfg.use_loop_acceleration = true;
        CegarResult cr = ChcCegar::solve(prob, cfg);
        CHECK(cr.status == LBool::SAT);
        std::string verr;
        CHECK_MSG(ChcVerifier::verify_solution(prob, cr.solution, verr), verr);
    }

    // 5. Adversarial soundness: non-convex disjunctive guard `(x <= 2 \/ x >= 8)` MUST NOT jump gap!
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun P (Int) Bool)
            (assert (P 0))
            (assert (forall ((x Int)) (=> (and (P x) (or (<= x 2) (>= x 8))) (P (+ x 1)))))
            (assert (forall ((x Int)) (=> (and (P x) (= x 9)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);

        CegarConfig cfg;
        cfg.use_loop_acceleration = true;
        CegarResult cr = ChcCegar::solve(prob, cfg);
        CHECK(cr.status == LBool::SAT);
        std::string verr;
        CHECK_MSG(ChcVerifier::verify_solution(prob, cr.solution, verr), verr);
    }

    // 6. Adversarial soundness: ResetConst variable in guard (`y` resets to 5, guard requires `y >= 8`)
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun P (Int Int) Bool)
            (assert (P 0 10))
            (assert (forall ((x Int) (y Int)) (=> (and (P x y) (< x 50) (>= y 8)) (P (+ x 1) 5))))
            (assert (forall ((x Int) (y Int)) (=> (and (P x y) (= x 2)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);

        CegarConfig cfg;
        cfg.use_loop_acceleration = true;
        CegarResult cr = ChcCegar::solve(prob, cfg);
        CHECK(cr.status == LBool::SAT);
        std::string verr;
        CHECK_MSG(ChcVerifier::verify_solution(prob, cr.solution, verr), verr);
    }

    std::cout << "[PASS] test_e3_linear_loop_acceleration_and_soundness\n";
    ++g_passed;
}

// =========================================================================
// S1 Spacer Upgrade Tests: Persistent ChcPropSolver, MIC+CTG+IUC+Drift,
// and Multi-Body Nonlinear Clause MBP
// =========================================================================

void test_spacer_s1_prop_solver_and_generalization_and_nonlinear_mbp() {
    // 1. Direct ChcPropSolver test: incremental monotone frames, UNSAT core + INF_LEVEL auto-push,
    //    relative-inductiveness check, MUST ReachFacts, and split per-clause mode (>6 clauses).
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun Inv (Int Int Bool) Bool)
            (assert (forall ((b Bool)) (Inv 0 0 b)))
            (assert (forall ((x Int) (y Int) (b Bool)) (=> (Inv x y b) (Inv (+ x 1) (+ y 1) b))))
            (assert (forall ((x Int) (y Int) (b Bool)) (=> (and (Inv x y b) (< x y)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        CHECK(prob.rels.size() == 1);

        ChcPropSolver prop(prob);
        Sort* is = th.int_sort();
        Sort* i2[2] = {is, is};
        TermVariable* p0 = prob.rels[0].canonical_params[0];
        TermVariable* p1 = prob.rels[0].canonical_params[1];
        TermVariable* p2 = prob.rels[0].canonical_params[2];
        Term* bad_lt = th.term(th.get_function("<", i2), p0, p1);
        Term* good_ge = th.term(th.get_function(">=", i2), p0, p1);

        // Before any lemma: bad_lt is NOT blocked in frame 1
        std::array<Term*, 1> bad_arr{bad_lt};
        CHECK(prop.is_blocked_in_frame(0, 1, bad_arr) == LBool::SAT);

        // Self-inductive transition check at INF_LEVEL immediately proves (p0 < p1) blocked at INF_LEVEL!
        std::array<Term*, 2> cube_pair{p2, bad_lt};
        PropCheckResult tr = prop.check_rel_transition(0, ChcPropSolver::INF_LEVEL, bad_arr, /*use_self_inductive=*/true);
        CHECK(tr.status == LBool::UNSAT);
        CHECK(tr.block_level == ChcPropSolver::INF_LEVEL);

        // Level-1 lemma blocks frame 1, NOT frame 2; INF_LEVEL lemma blocks all frames!
        prop.add_lemma(0, 1, good_ge);
        uint32_t blk_lvl = 0;
        CHECK(prop.is_blocked_in_frame(0, 1, bad_arr, &blk_lvl) == LBool::UNSAT);
        CHECK(blk_lvl == 1);
        CHECK(prop.is_blocked_in_frame(0, 2, bad_arr) == LBool::SAT);

        prop.add_lemma(0, ChcPropSolver::INF_LEVEL, good_ge);
        CHECK(prop.is_blocked_in_frame(0, 10, bad_arr, &blk_lvl) == LBool::UNSAT);
        CHECK(blk_lvl == ChcPropSolver::INF_LEVEL);

        // UNSAT core shrinks irrelevant literal `p2` from `{p2, bad_lt}` at body_lvl=1
        PropCheckResult tr2 = prop.check_rel_transition(0, 1, cube_pair, /*use_self_inductive=*/false);
        CHECK(tr2.status == LBool::UNSAT);
        CHECK(tr2.core_indices.size() == 1);
        CHECK(tr2.core_indices[0] == 1);

        // MUST check finds ground fact Inv(0, 0, b)
        Term* eq00 = th.mk_eq(p0, th.numeral(0, is));
        std::array<Term*, 1> init_cube{eq00};
        uint32_t cid = UINT32_MAX;
        std::vector<uint32_t> ch_rids;
        std::vector<Term*> hvals;
        CHECK(prop.check_rel_must(0, init_cube, cid, ch_rids, hvals));
        CHECK(hvals.size() == 3);
        prop.add_reach_fact(0, cid, hvals, ch_rids);
        CHECK(prop.reach_facts_for(0).size() == 1);
    }

    // 2. High-fan-in relation (>6 defining clauses) exercising split per-clause persistent mode
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun S (Int Int) Bool)
            (assert (S 0 0))
            (assert (forall ((x Int) (y Int)) (=> (and (S x y) (= x 0)) (S 1 (+ y 1)))))
            (assert (forall ((x Int) (y Int)) (=> (and (S x y) (= x 1)) (S 2 (+ y 1)))))
            (assert (forall ((x Int) (y Int)) (=> (and (S x y) (= x 2)) (S 3 (+ y 1)))))
            (assert (forall ((x Int) (y Int)) (=> (and (S x y) (= x 3)) (S 4 (+ y 1)))))
            (assert (forall ((x Int) (y Int)) (=> (and (S x y) (= x 4)) (S 5 (+ y 1)))))
            (assert (forall ((x Int) (y Int)) (=> (and (S x y) (= x 5)) (S 6 (+ y 1)))))
            (assert (forall ((x Int) (y Int)) (=> (and (S x y) (= x 6)) (S 7 (+ y 1)))))
            (assert (forall ((x Int) (y Int)) (=> (and (S x y) (not (= x y))) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        SpacerConfig sc;
        SpacerResult sr = ChcSpacer::solve(prob, sc);
        CHECK(sr.status == LBool::SAT);
        std::string verr;
        CHECK_MSG(ChcVerifier::verify_solution(prob, sr.solution, verr), verr);
    }

    // 3. Constant-drift opposite-sign linear-combination widening + cross-relation CTG propagation
    //    (two-phase bouncy counter: 2*A + C >= 0 and A >= B across itp1 -> itp2)
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun itp1 (Int Int Int) Bool)
            (declare-fun itp2 (Int Int Int) Bool)
            (assert (itp1 0 0 0))
            (assert (forall ((a Int) (b Int) (c Int))
                (=> (itp1 a b c) (itp1 (+ a 1) (+ b 1) (- c 2)))))
            (assert (forall ((a Int) (b Int) (c Int))
                (=> (itp1 a b c) (itp2 a b c))))
            (assert (forall ((a Int) (b Int) (c Int))
                (=> (itp2 a b c) (itp2 (- a 1) (- b 3) (+ c 2)))))
            (assert (forall ((a Int) (b Int) (c Int))
                (=> (and (itp2 a b c) (<= a 0) (or (> b 0) (< c 0))) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        SpacerConfig sc;
        sc.use_ctg = true;
        sc.use_drift_widening = true;
        SpacerResult sr = ChcSpacer::solve(prob, sc);
        CHECK(sr.status == LBool::SAT);
        std::string verr;
        CHECK_MSG(ChcVerifier::verify_solution(prob, sr.solution, verr), verr);
    }

    // 4. Guarded relational invariant (verifies inductive-literal promotion avoids 200-step unrolling)
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun inv (Int Int Int Int Int) Bool)
            (assert (forall ((e Int)) (=> (or (= e 0) (= e 1)) (inv 100 0 0 0 e))))
            (assert (forall ((n Int) (a Int) (b Int) (d Int) (c Int))
                (=> (and (inv n a b d c) (< d (* 2 n)))
                    (inv n (ite (= c 0) (+ a 1) a) (ite (= c 0) b (+ b 1)) (+ d 1) (ite (= c 0) 1 0)))))
            (assert (forall ((n Int) (a Int) (b Int) (d Int) (c Int))
                (=> (and (inv n a b d c) (>= d (* 2 n)) (not (= (+ a b) d))) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        SpacerConfig sc;
        SpacerResult sr = ChcSpacer::solve(prob, sc);
        CHECK(sr.status == LBool::SAT);
        CHECK(sr.max_level_reached <= 5);
        std::string verr;
        CHECK_MSG(ChcVerifier::verify_solution(prob, sr.solution, verr), verr);
    }

    // 5. Multi-body nonlinear clause MBP: McCarthy 91 (SAT) directly via ChcSpacer
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun mc (Int Int) Bool)
            (assert (forall ((x Int)) (=> (> x 100) (mc x (- x 10)))))
            (assert (forall ((x Int) (t Int) (r Int))
                (=> (and (<= x 100) (mc (+ x 11) t) (mc t r)) (mc x r))))
            (assert (forall ((x Int) (r Int))
                (=> (and (mc x r) (<= x 100) (not (= r 91))) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        SpacerConfig sc;
        SpacerResult sr = ChcSpacer::solve(prob, sc);
        CHECK(sr.status == LBool::SAT);
        std::string verr;
        CHECK_MSG(ChcVerifier::verify_solution(prob, sr.solution, verr), verr);
    }

    // 6. Multi-body nonlinear clause MBP: 3-body SAT and 2-body UNSAT with verified CEX
    {
        // 6a. 3-body nonlinear SAT: P(x) /\ Q(y) /\ R(z) => S(x + y + z)
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun P (Int) Bool)
            (declare-fun Q (Int) Bool)
            (declare-fun R (Int) Bool)
            (declare-fun S (Int) Bool)
            (assert (P 1))
            (assert (forall ((x Int)) (=> (P x) (P (+ x 2)))))
            (assert (Q 2))
            (assert (forall ((y Int)) (=> (Q y) (Q (+ y 2)))))
            (assert (R 3))
            (assert (forall ((z Int)) (=> (R z) (R (+ z 2)))))
            (assert (forall ((x Int) (y Int) (z Int))
                (=> (and (P x) (Q y) (R z)) (S (+ x y z)))))
            (assert (forall ((s Int)) (=> (and (S s) (< s 6)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        SpacerConfig sc;
        SpacerResult sr = ChcSpacer::solve(prob, sc);
        CHECK(sr.status == LBool::SAT);
        std::string verr;
        CHECK_MSG(ChcVerifier::verify_solution(prob, sr.solution, verr), verr);

        // 6b. 2-body nonlinear UNSAT (concrete derivation tree with branching)
        Theory th_u;
        th_u.set_logic(Logics::all_logic());
        ChcProblem uprob = parse_horn_script(th_u, R"(
            (set-logic HORN)
            (declare-fun T (Int) Bool)
            (assert (T 1))
            (assert (forall ((a Int) (b Int))
                (=> (and (T a) (T b) (< a 10) (< b 10)) (T (+ a b)))))
            (assert (forall ((x Int)) (=> (and (T x) (= x 4)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        SpacerResult sr_u = ChcSpacer::solve(uprob, sc);
        CHECK(sr_u.status == LBool::UNSAT);
        CHECK_MSG(ChcVerifier::verify_counterexample(uprob, sr_u.cex, verr), verr);
    }

    // 7. Nonlinear arithmetic + INF_LEVEL constant-drift widening directly via ChcSpacer
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun Inv (Int Int) Bool)
            (assert (Inv 5 1))
            (assert (forall ((x Int) (y Int)) (=> (Inv x y) (Inv x (* x y)))))
            (assert (forall ((x Int) (y Int)) (=> (and (Inv x y) (<= y 0)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        SpacerConfig sc;
        SpacerResult sr = ChcSpacer::solve(prob, sc);
        CHECK(sr.status == LBool::SAT);
        std::string verr;
        CHECK_MSG(ChcVerifier::verify_solution(prob, sr.solution, verr), verr);
    }

    // 8. Pure BV CHC under Spacer (verifies ChcPropSolver incremental BvTheory path)
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun B ((_ BitVec 8)) Bool)
            (assert (B (_ bv0 8)))
            (assert (forall ((x (_ BitVec 8)))
                (=> (and (B x) (bvult x (_ bv4 8))) (B (bvadd x (_ bv1 8))))))
            (assert (forall ((x (_ BitVec 8)))
                (=> (and (B x) (bvugt x (_ bv4 8))) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        SpacerConfig sc;
        SpacerResult sr = ChcSpacer::solve(prob, sc);
        CHECK(sr.status == LBool::SAT);
        std::string verr;
        CHECK_MSG(ChcVerifier::verify_solution(prob, sr.solution, verr), verr);
    }

    std::cout << "[PASS] test_spacer_s1_prop_solver_and_generalization_and_nonlinear_mbp\n";
    ++g_passed;
}

// =========================================================================
// E4 Tests: BV-Array Relation Params, Multi-Ctor BV-ADTs, ADT/Array Preprocessor
// =========================================================================

void test_e4_bv_arrays_bv_adts_and_preprocessor() {
    auto solve_and_verify = [](const std::string& smt2, LBool expected, bool preprocess = true,
                               bool check_no_ubv_to_int = false, const std::string& label = "") {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, smt2, ok, err);
        CHECK_MSG(ok, label + " parse failed: " + err);
        ChcSolver solver(th);
        solver.params().preprocess = preprocess;
        solver.params().timeout_ms = 5000;
        ChcSolveResult r = solver.solve_problem(prob);
        CHECK_MSG(r.status == expected, label + " unexpected status: " +
                  std::string(lbool_to_string(r.status)) + " (" + r.reason_unknown + ")");
        std::string verr;
        if (expected == LBool::SAT) {
            CHECK_MSG(ChcVerifier::verify_solution(prob, r.solution, verr), label + " sol verify: " + verr);
            if (check_no_ubv_to_int) {
                for (const RelSym& rs : prob.rels) {
                    if (const RelInvariant* inv = r.solution.find(rs.id)) {
                        if (inv->body) {
                            std::string s = inv->body->to_string();
                            CHECK_MSG(s.find("ubv_to_int") == std::string::npos,
                                      label + " leaked ubv_to_int in invariant: " + s);
                            CHECK_MSG(s.find("bvdt$") == std::string::npos,
                                      label + " leaked shadow bvdt$ in invariant: " + s);
                        }
                    }
                }
            }
        } else if (expected == LBool::UNSAT) {
            CHECK_MSG(ChcVerifier::verify_counterexample(prob, r.cex, verr), label + " cex verify: " + verr);
        }
    };

    // E4.1a: BV-Array relation params (const idx, sym idx, Bool-valued, Int-indexed, const array)
    solve_and_verify(R"(
        (set-logic HORN)
        (declare-fun A ((Array (_ BitVec 32) (_ BitVec 32)) (_ BitVec 32)) Bool)
        (assert (forall ((a (Array (_ BitVec 32) (_ BitVec 32))))
            (=> (= (select a #x00000000) #x00000005) (A a #x00000001))))
        (assert (forall ((a (Array (_ BitVec 32) (_ BitVec 32))) (i (_ BitVec 32)))
            (=> (and (A a i) (bvuge i #x00000001) (bvult i #x0000000a))
                (A (store a i #x0000002a) (bvadd i #x00000001)))))
        (assert (forall ((a (Array (_ BitVec 32) (_ BitVec 32))) (i (_ BitVec 32)))
            (=> (and (A a i) (distinct (select a #x00000000) #x00000005)) false)))
    )", LBool::SAT, true, true, "e4_bv_arr_const_idx_sat");

    solve_and_verify(R"(
        (set-logic HORN)
        (declare-fun A ((Array (_ BitVec 32) (_ BitVec 8)) (_ BitVec 32)) Bool)
        (assert (forall ((a (Array (_ BitVec 32) (_ BitVec 8))) (k (_ BitVec 32)))
            (=> (= (select a k) #x07) (A a k))))
        (assert (forall ((a (Array (_ BitVec 32) (_ BitVec 8))) (k (_ BitVec 32)) (j (_ BitVec 32)))
            (=> (and (A a k) (distinct j k)) (A (store a j #x09) k))))
        (assert (forall ((a (Array (_ BitVec 32) (_ BitVec 8))) (k (_ BitVec 32)))
            (=> (and (A a k) (distinct (select a k) #x07)) false)))
    )", LBool::SAT, true, true, "e4_bv_arr_sym_idx_sat");

    solve_and_verify(R"(
        (set-logic HORN)
        (declare-fun B ((Array (_ BitVec 8) Bool) (_ BitVec 8)) Bool)
        (assert (forall ((a (Array (_ BitVec 8) Bool)) (k (_ BitVec 8)))
            (=> (select a k) (B a k))))
        (assert (forall ((a (Array (_ BitVec 8) Bool)) (k (_ BitVec 8)) (j (_ BitVec 8)))
            (=> (and (B a k) (distinct j k)) (B (store a j false) k))))
        (assert (forall ((a (Array (_ BitVec 8) Bool)) (k (_ BitVec 8)))
            (=> (and (B a k) (not (select a k))) false)))
    )", LBool::SAT, true, true, "e4_bv_arr_bool_val_sat");

    solve_and_verify(R"(
        (set-logic HORN)
        (declare-fun C ((Array Int (_ BitVec 16)) Int) Bool)
        (assert (forall ((a (Array Int (_ BitVec 16))))
            (=> (bvule (select a 0) #x000a) (C a 1))))
        (assert (forall ((a (Array Int (_ BitVec 16))) (i Int))
            (=> (and (C a i) (>= i 1)) (C (store a i #x00ff) (+ i 1)))))
        (assert (forall ((a (Array Int (_ BitVec 16))) (i Int))
            (=> (and (C a i) (bvugt (select a 0) #x000a)) false)))
    )", LBool::SAT, true, true, "e4_bv_arr_int_idx_sat");

    // E4.1b: Nested BV-Array and multi-width BV-Array sort-aliasing disambiguation + const array
    solve_and_verify(R"(
        (set-logic HORN)
        (declare-fun M ((Array (_ BitVec 8) (_ BitVec 8)) (Array (_ BitVec 32) (_ BitVec 32))) Bool)
        (assert (M ((as const (Array (_ BitVec 8) (_ BitVec 8))) #x05)
                   ((as const (Array (_ BitVec 32) (_ BitVec 32))) #x00000009)))
        (assert (forall ((a (Array (_ BitVec 8) (_ BitVec 8))) (b (Array (_ BitVec 32) (_ BitVec 32))))
            (=> (M a b) (M (store a #x01 #x02) (store b #x00000001 #x00000003)))))
        (assert (forall ((a (Array (_ BitVec 8) (_ BitVec 8))) (b (Array (_ BitVec 32) (_ BitVec 32))))
            (=> (and (M a b) (or (distinct (select a #x00) #x05) (distinct (select b #x00000000) #x00000009))) false)))
    )", LBool::SAT, true, true, "e4_bv_arr_multiwidth_const_sat");

    solve_and_verify(R"(
        (set-logic HORN)
        (declare-fun N ((Array (_ BitVec 8) (Array (_ BitVec 8) (_ BitVec 8))) (_ BitVec 8)) Bool)
        (assert (forall ((m (Array (_ BitVec 8) (Array (_ BitVec 8) (_ BitVec 8)))))
            (=> (= (select (select m #x00) #x00) #x03) (N m #x01))))
        (assert (forall ((m (Array (_ BitVec 8) (Array (_ BitVec 8) (_ BitVec 8)))) (i (_ BitVec 8)))
            (=> (and (N m i) (bvuge i #x01) (bvult i #x05))
                (N (store m i (store (select m i) #x00 #x09)) (bvadd i #x01)))))
        (assert (forall ((m (Array (_ BitVec 8) (Array (_ BitVec 8) (_ BitVec 8)))) (i (_ BitVec 8)))
            (=> (and (N m i) (distinct (select (select m #x00) #x00) #x03)) false)))
    )", LBool::SAT, true, true, "e4_bv_arr_nested_sat");

    // E4.1c: BV-Array UNSAT counterexample verified via native BvArraySolver
    solve_and_verify(R"(
        (set-logic HORN)
        (declare-fun U ((Array (_ BitVec 8) (_ BitVec 8)) (_ BitVec 8)) Bool)
        (assert (forall ((a (Array (_ BitVec 8) (_ BitVec 8))))
            (=> (= (select a #x00) #x01) (U a #x00))))
        (assert (forall ((a (Array (_ BitVec 8) (_ BitVec 8))) (i (_ BitVec 8)))
            (=> (and (U a i) (bvult i #x03))
                (U (store a i (bvadd (select a i) #x01)) (bvadd i #x01)))))
        (assert (forall ((a (Array (_ BitVec 8) (_ BitVec 8))) (i (_ BitVec 8)))
            (=> (and (U a i) (= (select a #x00) #x02)) false)))
    )", LBool::UNSAT, true, false, "e4_bv_arr_unsat_cex");

    // E4.2a: Multi-constructor non-recursive BV-ADT (OptBV)
    solve_and_verify(R"(
        (set-logic HORN)
        (declare-datatypes ((OptBV 0)) (((None) (Some (val (_ BitVec 16))))))
        (declare-fun P (OptBV) Bool)
        (assert (P None))
        (assert (P (Some #x0000)))
        (assert (forall ((x OptBV))
            (=> (and (P x) ((_ is Some) x) (bvult (val x) #x0064))
                (P (Some (bvadd (val x) #x0001))))))
        (assert (forall ((x OptBV))
            (=> (and (P x) ((_ is Some) x) (bvugt (val x) #x0064)) false)))
    )", LBool::SAT, true, true, "e4_bv_adt_option_sat");

    // E4.2b: Recursive multi-ctor BV-ADT (BVList) SAT & UNSAT with preprocess=false AND preprocess=true
    const std::string bv_list_sat = R"(
        (set-logic HORN)
        (declare-datatypes ((BVList 0)) (((Nil) (Cons (hd (_ BitVec 8)) (tl BVList)))))
        (declare-fun P (BVList) Bool)
        (assert (P Nil))
        (assert (forall ((l BVList) (v (_ BitVec 8)))
            (=> (and (P l) (bvule v #x32)) (P (Cons v l)))))
        (assert (forall ((l BVList))
            (=> (and (P l) ((_ is Cons) l) (bvugt (hd l) #x32)) false)))
    )";
    solve_and_verify(bv_list_sat, LBool::SAT, false, true, "e4_bv_adt_list_sat_nopp");
    solve_and_verify(bv_list_sat, LBool::SAT, true, true, "e4_bv_adt_list_sat_pp");

    const std::string bv_list_unsat = R"(
        (set-logic HORN)
        (declare-datatypes ((BVList 0)) (((Nil) (Cons (hd (_ BitVec 8)) (tl BVList)))))
        (declare-fun P (BVList) Bool)
        (assert (P Nil))
        (assert (forall ((l BVList))
            (=> (P l) (P (Cons #x0a l)))))
        (assert (forall ((l BVList))
            (=> (and (P l) ((_ is Cons) l) (= (hd l) #x0a)) false)))
    )";
    solve_and_verify(bv_list_unsat, LBool::UNSAT, false, false, "e4_bv_adt_list_unsat_nopp");
    solve_and_verify(bv_list_unsat, LBool::UNSAT, true, false, "e4_bv_adt_list_unsat_pp");

    // E4.2c: Mutually recursive BV-ADTs (BvTree / BvForest) and parametric BV-ADT (Maybe (_ BitVec 8))
    solve_and_verify(R"(
        (set-logic HORN)
        (declare-datatypes ((BvTree 0) (BvForest 0))
            (((Leaf (lv (_ BitVec 8))) (Node (nv (_ BitVec 8)) (kids BvForest)))
             ((FNil) (FCons (ft BvTree) (fr BvForest)))))
        (declare-fun PT (BvTree) Bool)
        (declare-fun PF (BvForest) Bool)
        (assert (PF FNil))
        (assert (forall ((v (_ BitVec 8))) (=> (bvule v #x10) (PT (Leaf v)))))
        (assert (forall ((t BvTree) (f BvForest)) (=> (and (PT t) (PF f)) (PF (FCons t f)))))
        (assert (forall ((v (_ BitVec 8)) (f BvForest)) (=> (and (PF f) (bvule v #x10)) (PT (Node v f)))))
        (assert (forall ((t BvTree)) (=> (and (PT t) ((_ is Leaf) t) (bvugt (lv t) #x10)) false)))
        (assert (forall ((t BvTree)) (=> (and (PT t) ((_ is Node) t) (bvugt (nv t) #x10)) false)))
    )", LBool::SAT, false, true, "e4_bv_adt_mutual_rec_sat");

    solve_and_verify(R"(
        (set-logic HORN)
        (declare-datatypes ((Maybe 1)) ((par (T) ((Nothing) (Just (fromJust T))))))
        (declare-fun Q ((Maybe (_ BitVec 8))) Bool)
        (assert (Q (as Nothing (Maybe (_ BitVec 8)))))
        (assert (forall ((v (_ BitVec 8))) (=> (bvule v #x05) (Q (Just v)))))
        (assert (forall ((m (Maybe (_ BitVec 8))))
            (=> (and (Q m) ((_ is Just) m) (bvult (fromJust m) #x0a))
                (Q (Just (bvadd (fromJust m) #x01))))))
        (assert (forall ((m (Maybe (_ BitVec 8))))
            (=> (and (Q m) ((_ is Just) m) (bvugt (fromJust m) #x0a)) false)))
    )", LBool::SAT, false, true, "e4_bv_adt_param_sat");

    // E4.2d: Multi-ctor ADT containing BV-Array + BV fields
    solve_and_verify(R"(
        (set-logic HORN)
        (declare-datatypes ((Pkt 0))
            (((Empty) (Data (buf (Array (_ BitVec 8) (_ BitVec 8))) (len (_ BitVec 8))))))
        (declare-fun R (Pkt) Bool)
        (assert (R Empty))
        (assert (forall ((b (Array (_ BitVec 8) (_ BitVec 8))))
            (=> (= (select b #x00) #x07) (R (Data b #x01)))))
        (assert (forall ((p Pkt))
            (=> (and (R p) ((_ is Data) p) (bvult (len p) #x0a))
                (R (Data (store (buf p) (len p) #x63) (bvadd (len p) #x01))))))
        (assert (forall ((p Pkt))
            (=> (and (R p) ((_ is Data) p) (distinct (select (buf p) #x00) #x07)) false)))
    )", LBool::SAT, true, true, "e4_bv_adt_arr_combo_sat");

    // E4.3a: Recursive multi-ctor ADT constructor expansion (ctor-expansion1 pattern)
    solve_and_verify(R"(
        (set-logic HORN)
        (declare-datatypes ((List 0)) (((empty_list) (cons_list (head Int) (tail List)))))
        (declare-fun p (List) Bool)
        (declare-fun q (List) Bool)
        (assert (p empty_list))
        (assert (forall ((x List)) (=> (p x) (q (cons_list 1 x)))))
        (assert (forall ((x List)) (=> (and (p x) (not (= x empty_list))) false)))
        (assert (forall ((x List)) (=> (and (q x) (= x empty_list)) false)))
    )", LBool::SAT, true, false, "e4_ctor_expansion1_pattern");

    // E4.3b: Forward unconstrained-arg slicing + array read-over-write splitting
    solve_and_verify(R"(
        (set-logic HORN)
        (declare-datatypes ((Meta 0)) (((mk_meta (marr (Array Int Int)) (mtag Int)))))
        (declare-fun Loop (Meta (Array Int Int) Int) Bool)
        (assert (forall ((m Meta)) (Loop m ((as const (Array Int Int)) 5) 1)))
        (assert (forall ((m Meta) (a (Array Int Int)) (i Int))
            (=> (and (Loop m a i) (>= i 1) (< i 20))
                (Loop m (store a i 99) (+ i 1)))))
        (assert (forall ((m Meta) (a (Array Int Int)) (i Int))
            (=> (and (Loop m a i) (= (select (marr m) 0) 123) (distinct (select a 0) 5)) false)))
    )", LBool::SAT, true, false, "e4_forward_slice_and_row_split");

    // E4.4: Flattened signed-negative BV arithmetic + repeated sign-bit concat lowering
    solve_and_verify(R"(
        (set-logic HORN)
        (declare-fun S ((_ BitVec 8) (_ BitVec 32)) Bool)
        (assert (forall ((x (_ BitVec 8)))
            (=> (and (bvuge x #x00) (bvule x #x02)) (S x #x00000064))))
        (assert (forall ((x (_ BitVec 8)) (y (_ BitVec 32)))
            (=> (and (S x y) (bvuge y #x0000000a))
                (S x
                   (bvadd y (bvmul #xffffffff
                       (concat ((_ extract 7 7) x) ((_ extract 7 7) x) ((_ extract 7 7) x) ((_ extract 7 7) x)
                               ((_ extract 7 7) x) ((_ extract 7 7) x) ((_ extract 7 7) x) ((_ extract 7 7) x)
                               ((_ extract 7 7) x) ((_ extract 7 7) x) ((_ extract 7 7) x) ((_ extract 7 7) x)
                               ((_ extract 7 7) x) ((_ extract 7 7) x) ((_ extract 7 7) x) ((_ extract 7 7) x)
                               ((_ extract 7 7) x) ((_ extract 7 7) x) ((_ extract 7 7) x) ((_ extract 7 7) x)
                               ((_ extract 7 7) x) ((_ extract 7 7) x) ((_ extract 7 7) x) ((_ extract 7 7) x)
                               x)))))))
        (assert (forall ((x (_ BitVec 8)) (y (_ BitVec 32)))
            (=> (and (S x y) (or (bvsgt y #x00000064) (bvslt y #x00000000))) false)))
    )", LBool::SAT, true, true, "e4_bv_signed_neg_and_flat_concat");

    std::cout << "[PASS] test_e4_bv_arrays_bv_adts_and_preprocessor\n";
    ++g_passed;
}

// =========================================================================
// S2 Tests: Adaptive Portfolio, Karr->Spacer Synergy, Symex Acceleration,
//           :chc.accel Option, and Strict Timeout / Rlimit Enforcement
// =========================================================================

void test_s2_adaptive_portfolio_and_cross_module_synergies() {
    // 1. :chc.accel option round-trip in OptionMap & ChcParams
    {
        NullLogger logger;
        OptionMap opts(logger, false);
        CHECK(opts.has_option(":chc.accel"));
        CHECK(opts.chc_accel() == true);
        ChcParams p1 = ChcParams::from_option_map(opts);
        CHECK(p1.accel == true);

        opts.set(":chc.accel", false);
        CHECK(opts.chc_accel() == false);
        CHECK(std::get<bool>(opts.get(":chc.accel")) == false);
        ChcParams p2 = ChcParams::from_option_map(opts);
        CHECK(p2.accel == false);

        opts.set_from_string(":chc.accel", "true");
        CHECK(opts.chc_accel() == true);

        opts.set(":reproducible-resource-limit", static_cast<int64_t>(250));
        ChcParams p3 = ChcParams::from_option_map(opts);
        CHECK(p3.resource_limit == 250);
    }

    // 2. Karr -> ChcSpacer automatic initial lemma seeding (converges at N <= 2!) +
    //    unsound caller lemma rejection on base facts.
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun L1a (Int Int) Bool)
            (declare-fun L1b (Int Int) Bool)
            (declare-fun L2a (Int Int) Bool)
            (declare-fun L2b (Int Int) Bool)
            (declare-fun Dead (Int) Bool)
            (assert (L1a 0 0))
            (assert (forall ((x Int) (y Int)) (=> (L1a x y) (L1b (+ x 1) y))))
            (assert (forall ((x Int) (y Int)) (=> (L1b x y) (L1a x (+ y 1)))))
            (assert (forall ((x Int) (y Int)) (=> (L1a x y) (L2a x y))))
            (assert (forall ((x Int) (y Int)) (=> (and (L2a x y) (> y 0)) (L2b (- x 1) y))))
            (assert (forall ((x Int) (y Int)) (=> (L2b x y) (L2a x (- y 1)))))
            (assert (forall ((x Int)) (=> (Dead x) (Dead (+ x 1)))))
            (assert (forall ((x Int) (y Int)) (=> (and (L2a x y) (<= y 0) (distinct x 0)) false)))
            (assert (forall ((x Int)) (=> (and (Dead x) (= x 42)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);

        SpacerConfig sc;
        sc.use_karr_invariants = true;
        // Inject an intentionally UNSOUND caller lemma on L1a (`x = 999`) to ensure Spacer rejects it!
        auto l1a_id = prob.find_rel(prob.rels[0].fn);
        CHECK(l1a_id.has_value());
        uint32_t l1a = 0;
        for (const RelSym& r : prob.rels) {
            if (r.name == "L1a") { l1a = r.id; break; }
        }
        sc.initial_lemmas[l1a].push_back(
            th.mk_eq(prob.rels[l1a].canonical_params[0], th.numeral(999, th.int_sort())));

        SpacerResult sr = ChcSpacer::solve(prob, sc);
        CHECK(sr.status == LBool::SAT);
        CHECK(sr.max_level_reached <= 12);
        std::string verr;
        CHECK_MSG(ChcVerifier::verify_solution(prob, sr.solution, verr), verr);

        // Also check direct Karr-closed query converges at N <= 2
        ChcProblem prob_karr = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun Inv (Int Int Int) Bool)
            (declare-fun Dead (Int) Bool)
            (assert (Inv 0 0 5))
            (assert (forall ((x Int) (y Int) (z Int))
                (=> (Inv x y z) (Inv (+ x 1) (+ y 2) z))))
            (assert (forall ((x Int)) (=> (Dead x) (Dead (+ x 1)))))
            (assert (forall ((x Int) (y Int) (z Int))
                (=> (and (Inv x y z) (distinct (+ (* 2 x) z) (+ y 5))) false)))
            (assert (forall ((x Int)) (=> (and (Dead x) (= x 42)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        SpacerConfig sc2;
        sc2.use_karr_invariants = true;
        SpacerResult sr2 = ChcSpacer::solve(prob_karr, sc2);
        CHECK(sr2.status == LBool::SAT);
        CHECK(sr2.max_level_reached <= 2);
        CHECK_MSG(ChcVerifier::verify_solution(prob_karr, sr2.solution, verr), verr);
    }

    // 3. ChcAccelerator wired into ChcSymex + CEX back-expansion verified against original clauses
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun L (Int) Bool)
            (assert (L 0))
            (assert (forall ((x Int)) (=> (and (L x) (< x 400)) (L (+ x 1)))))
            (assert (forall ((x Int)) (=> (and (L x) (= x 400)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);

        // Without acceleration, depth=8 cannot reach x=400
        SymexConfig no_acc;
        no_acc.max_depth = 8;
        no_acc.use_loop_acceleration = false;
        SymexResult sr_no = ChcSymex::solve(prob, no_acc);
        CHECK(sr_no.status == LBool::UNKNOWN);

        // With acceleration, depth=8 reaches x=400 and expands CEX back to 400 original steps!
        SymexConfig with_acc;
        with_acc.max_depth = 8;
        with_acc.use_loop_acceleration = true;
        SymexResult sr_yes = ChcSymex::solve(prob, with_acc);
        CHECK(sr_yes.status == LBool::UNSAT);
        CHECK(sr_yes.accel_clauses_added == 1);
        for (const CexNode& n : sr_yes.cex.nodes) {
            CHECK(n.clause_id < prob.clauses.size());
        }
        std::string verr;
        CHECK_MSG(ChcVerifier::verify_counterexample(prob, sr_yes.cex, verr), verr);

        // Also via ChcSolver with engine="symex" and :chc.accel true
        ChcSolver solver(th);
        solver.params().engine = "symex";
        solver.params().accel = true;
        solver.params().symex_max_depth = 8;
        ChcSolveResult cr = solver.solve_problem(prob);
        CHECK(cr.status == LBool::UNSAT);
        CHECK_MSG(ChcVerifier::verify_counterexample(prob, cr.cex, verr), verr);
    }

    // 4. Adaptive portfolio routing: large-arity pure LIA-Lin, nonlinear LIA, pure BOOL, and
    //    div-containing LIA-Lin in both "auto" and "portfolio" modes
    {
        auto check_modes = [](const std::string& smt2, LBool expected, const std::string& label) {
            for (const char* eng : {"auto", "portfolio"}) {
                Theory th;
                th.set_logic(Logics::all_logic());
                bool ok = false;
                std::string err;
                ChcProblem prob = parse_horn_script(th, smt2, ok, err);
                CHECK_MSG(ok, label + " parse: " + err);
                ChcSolver solver(th);
                solver.params().engine = eng;
                solver.params().timeout_ms = 5000;
                ChcSolveResult r = solver.solve_problem(prob);
                CHECK_MSG(r.status == expected,
                          label + " (" + eng + ") got " + std::string(lbool_to_string(r.status)) +
                          " [" + r.reason_unknown + "]");
                std::string verr;
                if (expected == LBool::SAT) {
                    CHECK_MSG(ChcVerifier::verify_solution(prob, r.solution, verr), verr);
                } else if (expected == LBool::UNSAT) {
                    CHECK_MSG(ChcVerifier::verify_counterexample(prob, r.cex, verr), verr);
                }
            }
        };

        // 4a. Large-arity pure LIA-Lin (6 args, Spacer-first path)
        check_modes(R"(
            (set-logic HORN)
            (declare-fun Inv (Int Int Int Int Int Int) Bool)
            (assert (forall ((n Int))
                (=> (>= n 0) (Inv 0 0 0 n n 1))))
            (assert (forall ((a Int) (b Int) (c Int) (n Int) (m Int) (k Int))
                (=> (and (Inv a b c n m k) (< a n))
                    (Inv (+ a 1) (+ b 2) (+ c 3) n m k))))
            (assert (forall ((a Int) (b Int) (c Int) (n Int) (m Int) (k Int))
                (=> (and (Inv a b c n m k) (or (distinct (+ a b) c) (< m a) (distinct k 1))) false)))
        )", LBool::SAT, "s2_large_arity_lia_lin");

        // 4b. Nonlinear LIA (2-body clause, CEGAR-first + Spacer backup)
        check_modes(R"(
            (set-logic HORN)
            (declare-fun Mc (Int Int) Bool)
            (assert (forall ((x Int)) (=> (> x 100) (Mc x (- x 10)))))
            (assert (forall ((x Int) (y Int) (z Int))
                (=> (and (<= x 100) (Mc (+ x 11) y) (Mc y z)) (Mc x z))))
            (assert (forall ((x Int) (r Int))
                (=> (and (<= x 101) (Mc x r) (distinct r 91)) false)))
        )", LBool::SAT, "s2_nonlinear_lia_mc91");

        // 4c. Pure BOOL CHC
        check_modes(R"(
            (set-logic HORN)
            (declare-fun S (Bool Bool Bool) Bool)
            (assert (S true false true))
            (assert (forall ((a Bool) (b Bool) (c Bool))
                (=> (S a b c) (S b a (not (= a b))))))
            (assert (forall ((a Bool) (b Bool) (c Bool))
                (=> (and (S a b c) (not c)) false)))
        )", LBool::SAT, "s2_pure_bool");

        // 4d. Cross-module E1+E4 synergy: BV32-array + 3-variable relational invariant
        check_modes(R"(
            (set-logic HORN)
            (declare-fun Pal ((Array (_ BitVec 32) (_ BitVec 32)) (_ BitVec 32) (_ BitVec 32)) Bool)
            (assert (forall ((a (Array (_ BitVec 32) (_ BitVec 32))) (n (_ BitVec 32)))
                (=> (and (bvule n #x00000064) (= (select a #x00000000) #x0000002a))
                    (Pal a #x00000001 n))))
            (assert (forall ((a (Array (_ BitVec 32) (_ BitVec 32))) (i (_ BitVec 32)) (n (_ BitVec 32)))
                (=> (and (Pal a i n) (bvult i n))
                    (Pal (store a i #x00000007) (bvadd i #x00000001) n))))
            (assert (forall ((a (Array (_ BitVec 32) (_ BitVec 32))) (i (_ BitVec 32)) (n (_ BitVec 32)))
                (=> (and (Pal a i n) (distinct (select a #x00000000) #x0000002a)) false)))
        )", LBool::SAT, "s2_e1_e4_bv32_array");
    }

    // 5. Strict timeout, cancellation, and reproducible resource limit enforcement
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        // Nonlinear arithmetic loop requiring non-trivial invariants
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun P (Int Int Int) Bool)
            (assert (P 0 1 1))
            (assert (forall ((x Int) (y Int) (z Int))
                (=> (and (P x y z) (< x 100000)) (P (+ x 1) (+ y (* 2 x) 1) (+ z y)))))
            (assert (forall ((x Int) (y Int) (z Int))
                (=> (and (P x y z) (= x 100000) (< z 0)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);

        // 5a. Pre-cancelled TimeoutHandler returns immediately with "cancelled"
        {
            TimeoutHandler cancelled_tmo;
            cancelled_tmo.request_cancel();
            ChcSolver solver(th);
            solver.params().engine = "auto";
            ChcSolveResult r = solver.solve_problem(prob, &cancelled_tmo);
            CHECK(r.status == LBool::UNKNOWN);
            CHECK(r.reason_unknown == "cancelled");
        }

        // 5b. Tiny resource_limit returns cleanly with "resource-out"
        {
            ChcSolver solver(th);
            solver.params().engine = "portfolio";
            solver.params().preprocess = false;
            solver.params().resource_limit = 5;
            ChcSolveResult r = solver.solve_problem(prob);
            CHECK(r.status == LBool::UNKNOWN);
            CHECK(r.reason_unknown == "resource-out");
        }

        // 5c. Tight wall-clock timeout returns promptly (never hangs)
        {
            ChcSolver solver(th);
            solver.params().engine = "auto";
            solver.params().preprocess = false;
            solver.params().timeout_ms = 25;
            ChcSolveResult r = solver.solve_problem(prob);
            CHECK(r.status == LBool::UNKNOWN || r.status == LBool::SAT);
            CHECK(r.stats.last_time_sec < 2.0);
        }
    }

    // 6. Divisible-to-mod portable model output & pure-BV divisible back-translation (zero ubv_to_int leak)
    {
        // 6a. Non-BV Int parity invariant formats `(= (mod ... 2) 0)` without `(_ divisible ...)`
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun P (Int Int Int) Bool)
            (assert (forall ((a Int)) (P 0 0 (* 2 a))))
            (assert (forall ((a Int) (b Int) (c Int) (d Int) (e Int) (f Int))
                (=> (and (P a b c)
                         (or (and (= d (+ a 1)) (= e (+ b 1)))
                             (and (= d (- a 1)) (= e (- b 1))))
                         (= f (+ c d e)))
                    (P d e f))))
            (assert (forall ((a Int) (b Int) (c Int))
                (=> (and (P a b c) (= c 77)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        ChcSolver solver(th);
        solver.params().engine = "auto";
        ChcSolveResult r = solver.solve_problem(prob);
        CHECK(r.status == LBool::SAT);
        std::string mdl = solver.format_last_model();
        CHECK_MSG(mdl.find("divisible") == std::string::npos, "Model should not leak divisible: " + mdl);
        std::string verr;
        CHECK_MSG(ChcVerifier::verify_solution(prob, r.solution, verr), verr);

        // Also directly check format_model rewrites explicit `(_ divisible 2)` -> `(= (mod A 2) 0)`
        {
            ChcProblem p2 = parse_horn_script(th, R"(
                (set-logic HORN)
                (declare-fun Q (Int) Bool)
                (assert (Q 0))
                (assert (forall ((x Int)) (=> (and (Q x) (= x 1)) false)))
            )", ok, err);
            CHECK_MSG(ok, err);
            ChcSolution sol2;
            std::string_view idx2[1] = {"2"};
            Term* qa[1] = {p2.rels[0].canonical_params[0]};
            Term* div2 = th.term("divisible", idx2, nullptr, qa);
            sol2.set(0, p2.rels[0].fn, p2.rels[0].canonical_params, div2);
            std::string fm = sol2.format_model(th, p2);
            CHECK_MSG(fm.find("divisible") == std::string::npos, fm);
            CHECK_MSG(fm.find("mod") != std::string::npos, fm);
        }

        // 6b. BV8 Even parity under engine="spacer" back-translates `(_ divisible 2)` into pure BV!
        ChcProblem bv_prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun Even ((_ BitVec 8)) Bool)
            (assert (forall ((x (_ BitVec 8))) (Even (bvand x (_ bv254 8)))))
            (assert (forall ((x (_ BitVec 8))) (=> (and (Even x) (= (bvand x (_ bv1 8)) (_ bv1 8))) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        ChcSolver bv_solver(th);
        bv_solver.params().engine = "spacer";
        ChcSolveResult bvr = bv_solver.solve_problem(bv_prob);
        CHECK(bvr.status == LBool::SAT);
        std::string bv_mdl = bv_solver.format_last_model();
        CHECK_MSG(bv_mdl.find("ubv_to_int") == std::string::npos, "BV model leaked ubv_to_int: " + bv_mdl);
        CHECK_MSG(bv_mdl.find("divisible") == std::string::npos, "BV model leaked divisible: " + bv_mdl);
        CHECK_MSG(ChcVerifier::verify_solution(bv_prob, bvr.solution, verr), verr);
    }

    std::cout << "[PASS] test_s2_adaptive_portfolio_and_cross_module_synergies\n";
    ++g_passed;
}

// =========================================================================
// Quic3-Style Quantified Array Invariant Engine & Quantified Verifier Tests
// =========================================================================

void test_quant_array_verifier_and_quic3_engine() {
    // 1. ChcVerifier::verify_solution on VALID and INVALID quantified array invariants
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun inv ((Array Int Int) (Array Int Int) Int) Bool)
            (assert (inv ((as const (Array Int Int)) 10) ((as const (Array Int Int)) 11) 0))
            (assert (forall ((f (Array Int Int)) (g (Array Int Int)) (x Int))
                (=> (inv f g x) (inv (store f x 1) (store g x 2) (+ x 1)))))
            (assert (forall ((f (Array Int Int)) (g (Array Int Int)) (x Int) (i Int))
                (=> (inv f g x) (> (select g i) 0))))
        )", ok, err);
        CHECK_MSG(ok, err);

        Sort* is = th.int_sort();
        Sort* i2[2] = {is, is};
        const auto& cp = prob.rels[0].canonical_params;
        TermVariable* g_p = cp[1];
        TermVariable* x_p = cp[2];
        TermVariable* q = th.create_term_variable("q", is);
        std::array<TermVariable*, 1> qv{q};
        Term* sel_gq = th.term(th.get_select_fun(g_p->sort()), g_p, q);

        // 1a. Valid quantified invariant: (forall ((q Int)) (> (select g q) 0))
        {
            ChcSolution sol;
            Term* inv_body = th.forall(qv, th.term(th.get_function(smtlib::GT, i2), sel_gq, th.numeral(0, is)));
            sol.set(0, prob.rels[0].fn, cp, inv_body);
            std::string verr;
            CHECK_MSG(ChcVerifier::verify_solution(prob, sol, verr),
                      "Valid quantified array invariant must pass ChcVerifier: " + verr);
        }

        // 1b. Invalid quantified invariant (fails transition store g x 2): (> (select g q) 5)
        {
            ChcSolution sol;
            Term* bad_trans = th.forall(qv, th.term(th.get_function(smtlib::GT, i2), sel_gq, th.numeral(5, is)));
            sol.set(0, prob.rels[0].fn, cp, bad_trans);
            std::string verr;
            CHECK(!ChcVerifier::verify_solution(prob, sol, verr));
        }

        // 1c. Invalid quantified invariant (fails base const 11): (> (select g q) 15)
        {
            ChcSolution sol;
            Term* bad_base = th.forall(qv, th.term(th.get_function(smtlib::GT, i2), sel_gq, th.numeral(15, is)));
            sol.set(0, prob.rels[0].fn, cp, bad_base);
            std::string verr;
            CHECK(!ChcVerifier::verify_solution(prob, sol, verr));
        }

        // 1d. Invalid quantified invariant (fails query for arbitrary i): (forall q. q < x => g[q] > 0)
        {
            ChcSolution sol;
            Term* bad_query = th.forall(
                qv, th.mk_implies(th.term(th.get_function(smtlib::LT, i2), q, x_p),
                                  th.term(th.get_function(smtlib::GT, i2), sel_gq, th.numeral(0, is))));
            sol.set(0, prob.rels[0].fn, cp, bad_query);
            std::string verr;
            CHECK(!ChcVerifier::verify_solution(prob, sol, verr));
        }
    }

    // 2. Bounded range quantified invariant verifier check (valid vs off-by-one invalid)
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun Loop (Int Int (Array Int Int) Int Int) Bool)
            (assert (forall ((L Int) (A (Array Int Int)) (c Int) (n Int))
                (=> (and (> L 0) (> n 0)) (Loop L 0 A c n))))
            (assert (forall ((L Int) (i Int) (A (Array Int Int)) (c Int) (n Int))
                (=> (and (Loop L i A c n) (< i n))
                    (Loop L (+ i 1) (store A (+ L i) c) c n))))
            (assert (forall ((L Int) (i Int) (A (Array Int Int)) (c Int) (n Int) (k Int))
                (=> (and (Loop L i A c n) (<= 0 k) (< k i) (< (select A (+ L k)) c)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);

        Sort* is = th.int_sort();
        Sort* i2[2] = {is, is};
        const auto& cp = prob.rels[0].canonical_params; // L, i, A, c, n
        TermVariable* q = th.create_term_variable("q", is);
        std::array<TermVariable*, 1> qv{q};
        Term* leq_f_t = th.term(th.get_function(smtlib::LEQ, i2), cp[0], q);
        Term* plus_li = th.term(th.get_function(smtlib::PLUS, i2), cp[0], cp[1]);
        Term* lt_f_t = th.term(th.get_function(smtlib::LT, i2), q, plus_li);
        Term* sel_aq = th.term(th.get_select_fun(cp[2]->sort()), cp[2], q);
        Term* ge_c = th.term(th.get_function(smtlib::GEQ, i2), sel_aq, cp[3]);
        Term* ge_i0 = th.term(th.get_function(smtlib::GEQ, i2), cp[1], th.numeral(0, is));

        // 2a. Valid bounded quantified invariant
        {
            ChcSolution sol;
            Term* valid_inv = th.mk_and(ge_i0, th.forall(qv, th.mk_implies(th.mk_and(leq_f_t, lt_f_t), ge_c)));
            sol.set(0, prob.rels[0].fn, cp, valid_inv);
            std::string verr;
            CHECK_MSG(ChcVerifier::verify_solution(prob, sol, verr),
                      "Valid bounded quantified invariant must verify: " + verr);
        }

        // 2b. Off-by-one invalid bounded quantified invariant: q <= L + i fails base i = 0!
        {
            ChcSolution sol;
            Term* bad_hi = th.term(th.get_function(smtlib::LEQ, i2), q, plus_li);
            Term* bad_inv = th.mk_and(ge_i0, th.forall(qv, th.mk_implies(th.mk_and(leq_f_t, bad_hi), ge_c)));
            sol.set(0, prob.rels[0].fn, cp, bad_inv);
            std::string verr;
            CHECK(!ChcVerifier::verify_solution(prob, sol, verr));
        }
    }

    // Helper for running ChcQuantArray and verifying SAT/UNSAT soundly
    auto run_qa = [](const std::string& smt2, LBool expected, bool expect_quant, const std::string& label) {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, smt2, ok, err);
        CHECK_MSG(ok, label + " parse failed: " + err);

        QuantArrayConfig cfg;
        QuantArrayResult r = ChcQuantArray::solve(prob, cfg);
        CHECK_MSG(r.status == expected,
                  label + " expected " + std::string(lbool_to_string(expected)) +
                  ", got " + std::string(lbool_to_string(r.status)) +
                  " (" + r.reason_unknown + ")");
        if (expected == LBool::SAT) {
            if (expect_quant) {
                CHECK_MSG(r.quant_lemmas_learned >= 1, label + " expected quantified lemma");
            }
            std::string verr;
            CHECK_MSG(ChcVerifier::verify_solution(prob, r.solution, verr),
                      label + " ChcVerifier failed: " + verr);
        } else if (expected == LBool::UNSAT) {
            std::string verr;
            CHECK_MSG(ChcVerifier::verify_counterexample(prob, r.cex, verr),
                      label + " CEX verifier failed: " + verr);
        }
    };

    // 3. horn-arrays/splitting3 & splitting4 & splitting5 & splitting2 & splitting (UNSAT)
    run_qa(R"(
        (set-logic HORN)
        (declare-fun inv ((Array Int Int) (Array Int Int) Int) Bool)
        (assert (forall ((f (Array Int Int)) (g (Array Int Int)))
            (inv ((as const (Array Int Int)) 10) ((as const (Array Int Int)) 11) 0)))
        (assert (forall ((f (Array Int Int)) (g (Array Int Int)) (x Int))
            (=> (inv f g x) (inv (store f x 1) (store g x 2) (+ x 1)))))
        (assert (forall ((f (Array Int Int)) (g (Array Int Int)) (x Int) (i Int))
            (=> (inv f g x) (> (select g i) 0))))
    )", LBool::SAT, true, "splitting3");

    run_qa(R"(
        (set-logic HORN)
        (declare-fun inv ((Array Int Int) (Array Int Int) Int) Bool)
        (assert (forall ((f (Array Int Int)) (g (Array Int Int)))
            (inv ((as const (Array Int Int)) 10) ((as const (Array Int Int)) 10) 0)))
        (assert (forall ((f (Array Int Int)) (g (Array Int Int)) (x Int))
            (=> (inv f g x) (inv (store f x 1) (store g x 2) (+ x 1)))))
        (assert (forall ((f (Array Int Int)) (g (Array Int Int)) (x Int) (i Int))
            (=> (inv f g x) (> (select g i) 0))))
    )", LBool::SAT, true, "splitting4");

    run_qa(R"(
        (declare-datatypes ((k 0)) (((k (y Int)))))
        (declare-datatypes ((e 0)) (((e (f (Array Int k))))))
        (declare-datatypes ((g 0)) (((g (h (Array Int e))))))
        (declare-fun j (g) Bool)
        (assert (forall ((r g)) (=> (> (y (select (f (select (h r) 0)) 0)) 0) (j r))))
        (assert (forall ((r g)) (= (> (y (select (f (select (h r) 0)) 0)) 0) (j r))))
    )", LBool::SAT, false, "splitting5");

    run_qa(R"(
        (set-logic HORN)
        (declare-fun inv ((Array Int Int) (Array Int Int) Int) Bool)
        (assert (forall ((f (Array Int Int)) (g (Array Int Int))) (inv f g 0)))
        (assert (forall ((f (Array Int Int)) (g (Array Int Int)) (x Int))
            (=> (inv f g x) (inv (store f x 1) (store g x 2) (+ x 1)))))
        (assert (forall ((f (Array Int Int)) (g (Array Int Int)) (x Int))
            (=> (inv f g x) (or (<= x 0) (> (select g 0) (select f 0))))))
    )", LBool::SAT, true, "splitting2");

    run_qa(R"(
        (set-logic HORN)
        (declare-fun inv ((Array Int Int) (Array Int Int) Int Int) Bool)
        (assert (forall ((f (Array Int Int)) (g (Array Int Int))) (inv f g 0 0)))
        (assert (forall ((f (Array Int Int)) (g (Array Int Int)) (x Int) (y Int))
            (=> (inv f g x y) (inv f g (select f x) (select g y)))))
        (assert (forall ((f (Array Int Int)) (g (Array Int Int)) (x Int) (y Int))
            (=> (inv f g x y) (= x y))))
    )", LBool::UNSAT, false, "splitting_unsat");

    // 4. Quic3-style multi-phase array init + check (base pointer + counter + exit bound)
    run_qa(R"(
        (set-logic HORN)
        (declare-fun entry () Bool)
        (declare-fun init_loop (Int Int (Array Int Int) Int Int) Bool)
        (declare-fun check_loop (Int (Array Int Int) Int Int Int) Bool)
        (declare-fun err () Bool)
        (assert entry)
        (assert (forall ((base Int) (a (Array Int Int)) (c Int) (n Int))
            (=> (and entry (> base 0) (> n 0)) (init_loop base 0 a c n))))
        (assert (forall ((base Int) (i Int) (a (Array Int Int)) (c Int) (n Int))
            (=> (and (init_loop base i a c n) (< i n))
                (init_loop base (+ i 1) (store a (+ base i) c) c n))))
        (assert (forall ((base Int) (i Int) (a (Array Int Int)) (c Int) (n Int))
            (=> (and (init_loop base i a c n) (>= i n))
                (check_loop base a c 0 n))))
        (assert (forall ((base Int) (a (Array Int Int)) (c Int) (j Int) (n Int))
            (=> (and (check_loop base a c j n) (< j n) (>= (select a (+ base j)) c))
                (check_loop base a c (+ j 1) n))))
        (assert (forall ((base Int) (a (Array Int Int)) (c Int) (j Int) (n Int))
            (=> (and (check_loop base a c j n) (< j n) (< (select a (+ base j)) c)) err)))
        (assert (=> err false))
    )", LBool::SAT, true, "quic3_array_init_const");

    // 5. Quic3-style chained 2-stage array copy (`a1 -> a2 -> a3`, check `a1[q] = a3[q]`)
    run_qa(R"(
        (set-logic HORN)
        (declare-fun copy1 (Int (Array Int Int) Int (Array Int Int) Int Int (Array Int Int) Int) Bool)
        (declare-fun copy2 (Int (Array Int Int) Int (Array Int Int) Int Int (Array Int Int) Int) Bool)
        (declare-fun chk (Int (Array Int Int) Int (Array Int Int) Int Int) Bool)
        (assert (forall ((l1 Int) (a1 (Array Int Int)) (l2 Int) (a2 (Array Int Int))
                         (l3 Int) (a3 (Array Int Int)) (n Int))
            (=> (and (> l1 0) (> l2 0) (> l3 0) (> n 0))
                (copy1 l1 a1 l2 a2 0 l3 a3 n))))
        (assert (forall ((l1 Int) (a1 (Array Int Int)) (l2 Int) (a2 (Array Int Int))
                         (i Int) (l3 Int) (a3 (Array Int Int)) (n Int) (v Int))
            (=> (and (copy1 l1 a1 l2 a2 i l3 a3 n) (< i n))
                (copy1 l1 (store a1 (+ l1 i) v) l2 (store a2 (+ l2 i) v) (+ i 1) l3 a3 n))))
        (assert (forall ((l1 Int) (a1 (Array Int Int)) (l2 Int) (a2 (Array Int Int))
                         (i Int) (l3 Int) (a3 (Array Int Int)) (n Int))
            (=> (and (copy1 l1 a1 l2 a2 i l3 a3 n) (>= i n))
                (copy2 l1 a1 l2 a2 0 l3 a3 n))))
        (assert (forall ((l1 Int) (a1 (Array Int Int)) (l2 Int) (a2 (Array Int Int))
                         (i Int) (l3 Int) (a3 (Array Int Int)) (n Int))
            (=> (and (copy2 l1 a1 l2 a2 i l3 a3 n) (< i n))
                (copy2 l1 a1 l2 a2 (+ i 1) l3 (store a3 (+ l3 i) (select a2 (+ l2 i))) n))))
        (assert (forall ((l1 Int) (a1 (Array Int Int)) (l2 Int) (a2 (Array Int Int))
                         (i Int) (l3 Int) (a3 (Array Int Int)) (n Int))
            (=> (and (copy2 l1 a1 l2 a2 i l3 a3 n) (>= i n))
                (chk l1 a1 l3 a3 0 n))))
        (assert (forall ((l1 Int) (a1 (Array Int Int)) (l3 Int) (a3 (Array Int Int)) (j Int) (n Int))
            (=> (and (chk l1 a1 l3 a3 j n) (< j n) (= (select a1 (+ l1 j)) (select a3 (+ l3 j))))
                (chk l1 a1 l3 a3 (+ j 1) n))))
        (assert (forall ((l1 Int) (a1 (Array Int Int)) (l3 Int) (a3 (Array Int Int)) (j Int) (n Int))
            (=> (and (chk l1 a1 l3 a3 j n) (< j n) (distinct (select a1 (+ l1 j)) (select a3 (+ l3 j))))
                false)))
    )", LBool::SAT, true, "quic3_chained_copy2");

    // 6. Quic3-style running maximum over an array (`a[q] <= max_v` for `0 <= q < i`)
    run_qa(R"(
        (set-logic HORN)
        (declare-fun max_loop (Int (Array Int Int) Int Int Int) Bool)
        (assert (forall ((a (Array Int Int)) (n Int))
            (=> (> n 0) (max_loop 0 a (select a 0) 0 n))))
        (assert (forall ((l Int) (a (Array Int Int)) (m Int) (i Int) (n Int))
            (=> (and (max_loop l a m i n) (< i n))
                (max_loop l a (ite (> (select a (+ l i)) m) (select a (+ l i)) m) (+ i 1) n))))
        (assert (forall ((l Int) (a (Array Int Int)) (m Int) (i Int) (n Int) (k Int))
            (=> (and (max_loop l a m i n) (>= i n) (<= 0 k) (< k n) (> (select a (+ l k)) m))
                false)))
    )", LBool::SAT, true, "quic3_max_in_array");

    // 7. UNSAT array loop with concrete bug on step 2 (verifies counterexample soundness)
    run_qa(R"(
        (set-logic HORN)
        (declare-fun L ((Array Int Int) Int) Bool)
        (assert (L ((as const (Array Int Int)) 1) 0))
        (assert (forall ((a (Array Int Int)) (i Int))
            (=> (and (L a i) (< i 5))
                (L (store a i (ite (= i 2) (- 1) 1)) (+ i 1)))))
        (assert (forall ((a (Array Int Int)) (i Int) (k Int))
            (=> (and (L a i) (<= 0 k) (< k i) (< (select a k) 0)) false)))
    )", LBool::UNSAT, false, "quic3_buggy_array_unsat");

    // 8. Cancellation safety on ChcQuantArray
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun P ((Array Int Int) Int) Bool)
            (assert (P ((as const (Array Int Int)) 0) 0))
            (assert (forall ((a (Array Int Int)) (i Int))
                (=> (P a i) (P (store a i 1) (+ i 1)))))
            (assert (forall ((a (Array Int Int)) (i Int))
                (=> (and (P a i) (< (select a 0) 0)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        TimeoutHandler cancelled;
        cancelled.request_cancel();
        QuantArrayResult r = ChcQuantArray::solve(prob, {}, &cancelled);
        CHECK(r.status == LBool::UNKNOWN);
    }

    std::cout << "[PASS] test_quant_array_verifier_and_quic3_engine\n";
    ++g_passed;
}

// =========================================================================
// Native Bit-Level IC3/PDR Engine (`ChcBitIc3`) Unit Tests
// =========================================================================

void test_bit_ic3_native_engine() {
    std::string verr;

    // 1. Bitwise safe loops (bvand, bvor, bvxor, bvshl, bvlshr, bvashr, extract)
    {
        // 1a. Bitwise even-parity + shift + XOR safe loop
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun Loop ((_ BitVec 16)) Bool)
            (assert (forall ((x (_ BitVec 16)))
                (Loop (bvand x #xfffe))))
            (assert (forall ((x (_ BitVec 16)) (m (_ BitVec 16)))
                (=> (Loop x)
                    (Loop (bvxor x (bvshl m #x0001))))))
            (assert (forall ((x (_ BitVec 16)))
                (=> (and (Loop x) (= (bvand x #x0001) #x0001)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        CHECK(ChcBitIc3::is_applicable(prob));

        BitIc3Result r = ChcBitIc3::solve(prob);
        CHECK_MSG(r.status == LBool::SAT, "1a expected sat, got " + r.reason_unknown);
        CHECK_MSG(ChcVerifier::verify_solution(prob, r.solution, verr), verr);
        std::string mdl = r.solution.format_model(th, prob);
        CHECK_MSG(mdl.find("ubv_to_int") == std::string::npos, mdl);
        CHECK_MSG(mdl.find("divisible") == std::string::npos, mdl);
        CHECK_MSG(mdl.find("extract") != std::string::npos || mdl.find("bvand") != std::string::npos, mdl);

        // Also verify pure IC3 core with unit Houdini disabled
        BitIc3Config no_h;
        no_h.use_unit_houdini = false;
        BitIc3Result r2 = ChcBitIc3::solve(prob, no_h);
        CHECK_MSG(r2.status == LBool::SAT, "1a (no houdini) expected sat, got " + r2.reason_unknown);
        CHECK_MSG(ChcVerifier::verify_solution(prob, r2.solution, verr), verr);
    }

    {
        // 1b. Non-unit relational BV invariant (every bit flips freely; forces MIC+CTG+frames!)
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun Rel ((_ BitVec 8) (_ BitVec 8)) Bool)
            (assert (forall ((x (_ BitVec 8))) (Rel x x)))
            (assert (forall ((x (_ BitVec 8)) (y (_ BitVec 8)) (m (_ BitVec 8)))
                (=> (Rel x y)
                    (Rel (bvxor x m) (bvxor y m)))))
            (assert (forall ((x (_ BitVec 8)) (y (_ BitVec 8)))
                (=> (and (Rel x y)
                         (= ((_ extract 0 0) x) #b1)
                         (= ((_ extract 0 0) y) #b0))
                    false)))
        )", ok, err);
        CHECK_MSG(ok, err);

        BitIc3Result r = ChcBitIc3::solve(prob);
        CHECK_MSG(r.status == LBool::SAT, "1b expected sat, got " + r.reason_unknown);
        CHECK_MSG(ChcVerifier::verify_solution(prob, r.solution, verr), verr);
        CHECK(r.max_level_reached >= 1);

        // Non-contiguous multi-bit mask invariant (bvand / bvor / bvxor)
        ChcProblem prob2 = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun Mask ((_ BitVec 32)) Bool)
            (assert (forall ((x (_ BitVec 32)))
                (Mask (bvor (bvand x #x0000ff00) #x00000005))))
            (assert (forall ((x (_ BitVec 32)) (m (_ BitVec 32)))
                (=> (Mask x)
                    (Mask (bvxor x (bvand m #x0000ff00))))))
            (assert (forall ((x (_ BitVec 32)))
                (=> (and (Mask x) (= (bvand x #x00ff00ff) #x00000004)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        BitIc3Result r2 = ChcBitIc3::solve(prob2);
        CHECK_MSG(r2.status == LBool::SAT, "1b-mask expected sat, got " + r2.reason_unknown);
        CHECK_MSG(ChcVerifier::verify_solution(prob2, r2.solution, verr), verr);
    }

    {
        // 1c. 32-bit arithmetic + unsigned comparison safe loop (100,000 steps)
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun Inv ((_ BitVec 32) (_ BitVec 32)) Bool)
            (assert (forall ((x (_ BitVec 32)))
                (=> (bvult x (_ bv100000 32)) (Inv x (_ bv0 32)))))
            (assert (forall ((x (_ BitVec 32)) (y (_ BitVec 32)))
                (=> (and (Inv x y) (bvult y x))
                    (Inv x (bvadd (_ bv1 32) y)))))
            (assert (forall ((x (_ BitVec 32)))
                (=> (Inv x (_ bv200000 32)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        BitIc3Result r = ChcBitIc3::solve(prob);
        CHECK_MSG(r.status == LBool::SAT, "1c expected sat, got " + r.reason_unknown);
        CHECK_MSG(ChcVerifier::verify_solution(prob, r.solution, verr), verr);
    }

    {
        // 1d. Disjunctive let-heavy VMT-style Bool + BitVec transition system
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun state (Bool Bool (_ BitVec 16) (_ BitVec 16)) Bool)
            (assert (forall ((a Bool) (b Bool) (x (_ BitVec 16)) (y (_ BitVec 16)))
                (=> (and (not a) (not b) (= x #x0002) (= y #x0000))
                    (state a b x y))))
            (assert (forall ((a Bool) (b Bool) (a1 Bool) (b1 Bool)
                             (x (_ BitVec 16)) (y (_ BitVec 16))
                             (x1 (_ BitVec 16)) (y1 (_ BitVec 16)))
                (=> (and (state a b x y)
                         (let ((br1 (and (not a) (not b) a1 (not b1)
                                         (= x1 (bvadd x #x0002)) (= y1 (bvadd y #x0004))))
                               (br2 (and a (not b) (not a1) (not b1)
                                         (= x1 (bvxor x #x0004)) (= y1 y))))
                           (or br1 br2)))
                    (state a1 b1 x1 y1))))
            (assert (forall ((a Bool) (b Bool) (x (_ BitVec 16)) (y (_ BitVec 16)))
                (=> (and (state a b x y)
                         (or b (= (bvand x #x0001) #x0001) (= (bvand y #x0003) #x0002)))
                    false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        BitIc3Result r = ChcBitIc3::solve(prob);
        CHECK_MSG(r.status == LBool::SAT, "1d expected sat, got " + r.reason_unknown);
        CHECK_MSG(ChcVerifier::verify_solution(prob, r.solution, verr), verr);
    }

    // 2. Unsafe BV traces & exact ground counterexample decoding
    {
        // 2a. 8-step bvshl shift-out wrap-around counterexample
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun S ((_ BitVec 8)) Bool)
            (assert (S #x01))
            (assert (forall ((x (_ BitVec 8)))
                (=> (S x) (S (bvshl x #x01)))))
            (assert (forall ((x (_ BitVec 8)))
                (=> (and (S x) (= x #x00)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        BitIc3Result r = ChcBitIc3::solve(prob);
        CHECK_MSG(r.status == LBool::UNSAT, "2a expected unsat, got " + r.reason_unknown);
        CHECK(r.cex.valid);
        CHECK(r.cex.nodes.size() == 10); // fact + 8 shifts + query
        CHECK(r.cex.nodes[0].head_instance.has_value());
        CHECK(r.cex.nodes[0].head_instance->args.size() == 1);
        CHECK(r.cex.nodes[0].head_instance->args[0]->is_constant());
        CHECK(r.cex.nodes[0].head_instance->args[0]->as_const()->as_bigint() == BigInt(1));
        CHECK(r.cex.nodes[8].head_instance.has_value());
        CHECK(r.cex.nodes[8].head_instance->args[0]->as_const()->as_bigint() == BigInt(0));
        CHECK_MSG(ChcVerifier::verify_counterexample(prob, r.cex, verr), verr);

        // 2b. 0-step immediate counterexample (Init /\ Bad)
        ChcProblem prob0 = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun Q ((_ BitVec 8) Bool) Bool)
            (assert (Q #x05 true))
            (assert (forall ((x (_ BitVec 8)) (b Bool))
                (=> (and (Q x b) b (= (bvand x #x01) #x01)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        BitIc3Result r0 = ChcBitIc3::solve(prob0);
        CHECK(r0.status == LBool::UNSAT);
        CHECK(r0.cex.valid && r0.cex.nodes.size() == 2);
        CHECK_MSG(ChcVerifier::verify_counterexample(prob0, r0.cex, verr), verr);

        // 2c. Direct query counterexample (no relations, quantifier-free HornClause)
        ChcProblem prob_dir(th);
        {
            Term* mask = th.bitvec_const(BigInt(0x0f), 8);
            TermVariable* xv = th.create_term_variable("x", mask->sort());
            Term* xor_args[2] = {xv, mask};
            Term* xored = th.term("bvxor", xor_args);
            HornClause dc;
            dc.constraint = th.mk_eq(xored, th.bitvec_const(BigInt(0xa5), 8));
            dc.vars = {xv};
            prob_dir.add_clause(std::move(dc));
        }
        BitIc3Result rdir = ChcBitIc3::solve(prob_dir);
        CHECK_MSG(rdir.status == LBool::UNSAT, "2c expected unsat, got " + rdir.reason_unknown);
        CHECK(rdir.cex.valid && rdir.cex.nodes.size() == 1);
        CHECK_MSG(ChcVerifier::verify_counterexample(prob_dir, rdir.cex, verr), verr);

        // 2d. 10-step arithmetic loop unsafe trace
        ChcProblem prob10 = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun Inv ((_ BitVec 32) (_ BitVec 32)) Bool)
            (assert (forall ((x (_ BitVec 32)))
                (=> (bvult x (_ bv20 32)) (Inv x (_ bv0 32)))))
            (assert (forall ((x (_ BitVec 32)) (y (_ BitVec 32)))
                (=> (and (Inv x y) (bvult y x))
                    (Inv x (bvadd (_ bv1 32) y)))))
            (assert (forall ((x (_ BitVec 32)))
                (=> (Inv x (_ bv10 32)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        BitIc3Result r10 = ChcBitIc3::solve(prob10);
        CHECK(r10.status == LBool::UNSAT);
        CHECK(r10.cex.valid);
        CHECK_MSG(ChcVerifier::verify_counterexample(prob10, r10.cex, verr), verr);
    }

    // 3. Multi-relation linear BV chains, width conversions, cycles, unreachable & 0-arity rels
    {
        // 3a. Multi-relation chain with sign_extend, zero_extend, concat, extract, unreachable rel & 0-arity Err
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun R1 ((_ BitVec 4)) Bool)
            (declare-fun R2 ((_ BitVec 8)) Bool)
            (declare-fun R3 ((_ BitVec 16)) Bool)
            (declare-fun Dead ((_ BitVec 8)) Bool)
            (declare-fun Err () Bool)
            (assert (R1 #b1111))
            (assert (forall ((x (_ BitVec 4)))
                (=> (R1 x) (R2 ((_ sign_extend 4) x)))))
            (assert (forall ((y (_ BitVec 8)))
                (=> (R2 y) (R3 (concat #x00 y)))))
            (assert (forall ((z (_ BitVec 16)))
                (=> (and (R3 z) (not (= z #x00ff))) Err)))
            (assert (forall ((d (_ BitVec 8)))
                (=> (Dead d) Err)))
            (assert (=> Err false))
        )", ok, err);
        CHECK_MSG(ok, err);
        BitIc3Result r = ChcBitIc3::solve(prob);
        CHECK_MSG(r.status == LBool::SAT, "3a expected sat, got " + r.reason_unknown);
        CHECK_MSG(ChcVerifier::verify_solution(prob, r.solution, verr), verr);

        // 3b. Multi-relation alternating cycle P <-> Q with relational bit-equality invariant
        ChcProblem prob_cyc = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun P ((_ BitVec 8) (_ BitVec 8)) Bool)
            (declare-fun Q ((_ BitVec 8) (_ BitVec 8)) Bool)
            (assert (forall ((a (_ BitVec 8))) (P a (bvnot a))))
            (assert (forall ((a (_ BitVec 8)) (b (_ BitVec 8)) (m (_ BitVec 8)))
                (=> (P a b) (Q (bvxor a m) (bvxor b m)))))
            (assert (forall ((a (_ BitVec 8)) (b (_ BitVec 8)))
                (=> (Q a b) (P ((_ rotate_left 1) a) ((_ rotate_left 1) b)))))
            (assert (forall ((a (_ BitVec 8)) (b (_ BitVec 8)))
                (=> (and (Q a b) (= ((_ extract 3 3) a) ((_ extract 3 3) b))) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        BitIc3Result rc = ChcBitIc3::solve(prob_cyc);
        CHECK_MSG(rc.status == LBool::SAT, "3b cycle expected sat, got " + rc.reason_unknown);
        CHECK_MSG(ChcVerifier::verify_solution(prob_cyc, rc.solution, verr), verr);

        // 3c. Multi-relation unsafe chain with BV arithmetic + div/rem + define-fun
        ChcProblem prob_chain_u = parse_horn_script(th, R"(
            (set-logic HORN)
            (define-fun step ((v (_ BitVec 8))) (_ BitVec 8) (bvadd (bvurem v #x07) #x01))
            (declare-fun A ((_ BitVec 8)) Bool)
            (declare-fun B ((_ BitVec 8)) Bool)
            (declare-fun C ((_ BitVec 8)) Bool)
            (assert (A #x09))
            (assert (forall ((x (_ BitVec 8))) (=> (A x) (B (step x)))))
            (assert (forall ((x (_ BitVec 8))) (=> (B x) (C (bvmul x #x02)))))
            (assert (forall ((x (_ BitVec 8))) (=> (and (C x) (= x #x06)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        BitIc3Result rcu = ChcBitIc3::solve(prob_chain_u);
        CHECK_MSG(rcu.status == LBool::UNSAT, "3c chain expected unsat, got " + rcu.reason_unknown);
        CHECK(rcu.cex.valid && rcu.cex.nodes.size() == 4);
        CHECK_MSG(ChcVerifier::verify_counterexample(prob_chain_u, rcu.cex, verr), verr);
    }

    // 4. Eligibility guards (max_state_bits, non-BV, nonlinear, global uninterpreted symbol, timeout)
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;

        // 4a. max_state_bits guard returns UNKNOWN gracefully
        ChcProblem prob32 = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun Wide ((_ BitVec 32)) Bool)
            (assert (Wide #x00000000))
            (assert (forall ((x (_ BitVec 32))) (=> (and (Wide x) (= x #x00000001)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        BitIc3Config small_cfg;
        small_cfg.max_state_bits = 16;
        std::string why;
        CHECK(!ChcBitIc3::is_applicable(prob32, small_cfg, &why));
        CHECK(why == "max-state-bits-exceeded");
        BitIc3Result r_lim = ChcBitIc3::solve(prob32, small_cfg);
        CHECK(r_lim.status == LBool::UNKNOWN);
        CHECK(r_lim.reason_unknown.find("max-state-bits-exceeded") != std::string::npos);

        // 4b. Non-BV Int CHC rejected cleanly
        ChcProblem prob_int = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun P (Int) Bool)
            (assert (P 0))
            (assert (forall ((x Int)) (=> (and (P x) (= x 1)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        CHECK(!ChcBitIc3::is_applicable(prob_int));

        // 4c. Nonlinear BV CHC supported (both SAT inductive invariant and UNSAT tree CEX)
        {
            Theory th_nl;
            th_nl.set_logic(Logics::all_logic());
            ChcProblem prob_nl = parse_horn_script(th_nl, R"(
                (set-logic HORN)
                (declare-fun N ((_ BitVec 8)) Bool)
                (assert (N #x00))
                (assert (forall ((x (_ BitVec 8)) (y (_ BitVec 8)))
                    (=> (and (N x) (N y)) (N (bvadd x y)))))
                (assert (forall ((x (_ BitVec 8))) (=> (and (N x) (= x #x01)) false)))
            )", ok, err);
            CHECK_MSG(ok, err);
            CHECK(ChcBitIc3::is_applicable(prob_nl));

            BitIc3Result r_nl = ChcBitIc3::solve(prob_nl);
            CHECK_MSG(r_nl.status == LBool::SAT, "4c nl sat expected sat, got " + r_nl.reason_unknown);
            CHECK_MSG(ChcVerifier::verify_solution(prob_nl, r_nl.solution, verr), verr);

            // Also verify nonlinear IC3 core with Houdini disabled
            BitIc3Config no_h;
            no_h.use_unit_houdini = false;
            no_h.use_word_houdini = false;
            BitIc3Result r_nl_noh = ChcBitIc3::solve(prob_nl, no_h);
            CHECK_MSG(r_nl_noh.status == LBool::SAT, "4c nl (no houdini) expected sat, got " + r_nl_noh.reason_unknown);
            CHECK_MSG(ChcVerifier::verify_solution(prob_nl, r_nl_noh.solution, verr), verr);

            // 4c-ii. Nonlinear BV CHC UNSAT with tree counterexample (1 + (1 + 1) = 3)
            Theory th_nlu;
            th_nlu.set_logic(Logics::all_logic());
            ChcProblem prob_nl_unsat = parse_horn_script(th_nlu, R"(
                (set-logic HORN)
                (declare-fun U ((_ BitVec 8)) Bool)
                (assert (U #x01))
                (assert (forall ((x (_ BitVec 8)) (y (_ BitVec 8)))
                    (=> (and (U x) (U y)) (U (bvadd x y)))))
                (assert (forall ((x (_ BitVec 8))) (=> (and (U x) (= x #x03)) false)))
            )", ok, err);
            CHECK_MSG(ok, err);
            CHECK(ChcBitIc3::is_applicable(prob_nl_unsat));
            BitIc3Result r_nlu = ChcBitIc3::solve(prob_nl_unsat);
            CHECK_MSG(r_nlu.status == LBool::UNSAT, "4c nl unsat expected unsat, got " + r_nlu.reason_unknown);
            CHECK(r_nlu.cex.valid);
            CHECK_MSG(ChcVerifier::verify_counterexample(prob_nl_unsat, r_nlu.cex, verr), verr);

            // 4c-iii. Multi-body query BV CHC (SAT)
            Theory th_mq;
            th_mq.set_logic(Logics::all_logic());
            ChcProblem prob_mq = parse_horn_script(th_mq, R"(
                (set-logic HORN)
                (declare-fun P ((_ BitVec 8)) Bool)
                (declare-fun Q ((_ BitVec 8)) Bool)
                (assert (P #x02))
                (assert (Q #x04))
                (assert (forall ((x (_ BitVec 8))) (=> (P x) (P (bvadd x #x02)))))
                (assert (forall ((y (_ BitVec 8))) (=> (Q y) (Q (bvadd y #x04)))))
                (assert (forall ((x (_ BitVec 8)) (y (_ BitVec 8)))
                    (=> (and (P x) (Q y) (= (bvadd x y) #x07)) false)))
            )", ok, err);
            CHECK_MSG(ok, err);
            BitIc3Result r_mq = ChcBitIc3::solve(prob_mq);
            CHECK_MSG(r_mq.status == LBool::SAT, "4c multi-body query expected sat, got " + r_mq.reason_unknown);
            CHECK_MSG(ChcVerifier::verify_solution(prob_mq, r_mq.solution, verr), verr);

            // 4c-iv. COI dead state-bit pruning drops unused 32-bit param so small max_state_bits passes
            Theory th_coi;
            th_coi.set_logic(Logics::all_logic());
            ChcProblem prob_coi = parse_horn_script(th_coi, R"(
                (set-logic HORN)
                (declare-fun S ((_ BitVec 8) (_ BitVec 32)) Bool)
                (assert (forall ((d (_ BitVec 32))) (S #x00 d)))
                (assert (forall ((x (_ BitVec 8)) (d (_ BitVec 32)) (d1 (_ BitVec 32)))
                    (=> (and (S x d) (= d1 d)) (S (bvadd x #x02) d1))))
                (assert (forall ((x (_ BitVec 8)) (d (_ BitVec 32)))
                    (=> (and (S x d) (= (bvand x #x01) #x01)) false)))
            )", ok, err);
            CHECK_MSG(ok, err);
            BitIc3Config coi_cfg;
            coi_cfg.max_state_bits = 16;
            CHECK(ChcBitIc3::is_applicable(prob_coi, coi_cfg));
            BitIc3Result r_coi = ChcBitIc3::solve(prob_coi, coi_cfg);
            CHECK_MSG(r_coi.status == LBool::SAT, "4c coi expected sat, got " + r_coi.reason_unknown);
            CHECK(r_coi.pruned_state_bits >= 32);
            CHECK_MSG(ChcVerifier::verify_solution(prob_coi, r_coi.solution, verr), verr);

            // 4c-v. VMT-style PC-mode BV counter (free BV Init + bad-PC sink) -> per-PC-mode word Houdini
            Theory th_pc;
            th_pc.set_logic(Logics::all_logic());
            ChcProblem prob_pc = parse_horn_script(th_pc, R"(
                (set-logic HORN)
                (declare-fun State (Bool Bool (_ BitVec 32) (_ BitVec 32)) Bool)
                ; Init fixes PC=(false, false) and leaves x, n completely free
                (assert (forall ((x (_ BitVec 32)) (n (_ BitVec 32)))
                    (State false false x n)))
                ; Enter loop mode PC=(true, false) with 0 <=s n and x = n
                (assert (forall ((x (_ BitVec 32)) (n (_ BitVec 32)) (x1 (_ BitVec 32)) (n1 (_ BitVec 32)))
                    (=> (and (State false false x n) (bvsle #x00000000 n1) (= x1 n1))
                        (State true false x1 n1))))
                ; Loop step decrements x while x >s 0
                (assert (forall ((x (_ BitVec 32)) (n (_ BitVec 32)))
                    (=> (and (State true false x n) (bvslt #x00000000 x))
                        (State true false (bvsub x #x00000001) n))))
                ; Bad transition if x <s 0 in loop mode -> error sink PC=(true, true)
                (assert (forall ((x (_ BitVec 32)) (n (_ BitVec 32)) (x1 (_ BitVec 32)) (n1 (_ BitVec 32)))
                    (=> (and (State true false x n) (bvslt x #x00000000))
                        (State true true x1 n1))))
                ; Error sink self-loop leaves BV registers unconstrained
                (assert (forall ((x (_ BitVec 32)) (n (_ BitVec 32)) (x1 (_ BitVec 32)) (n1 (_ BitVec 32)))
                    (=> (State true true x n) (State true true x1 n1))))
                (assert (forall ((x (_ BitVec 32)) (n (_ BitVec 32)))
                    (=> (State true true x n) false)))
            )", ok, err);
            CHECK_MSG(ok, err);
            BitIc3Result r_pc = ChcBitIc3::solve(prob_pc);
            CHECK_MSG(r_pc.status == LBool::SAT, "4c pc-mode expected sat, got " + r_pc.reason_unknown);
            CHECK(r_pc.word_lemmas_learned > 0);
            CHECK_MSG(ChcVerifier::verify_solution(prob_pc, r_pc.solution, verr), verr);

            // 4c-vi. Relational 2-bit / word equality invariant (x == y) + compact reconstruction
            Theory th_eq;
            th_eq.set_logic(Logics::all_logic());
            ChcProblem prob_eq = parse_horn_script(th_eq, R"(
                (set-logic HORN)
                (declare-fun E ((_ BitVec 16) (_ BitVec 16)) Bool)
                (assert (forall ((a (_ BitVec 16))) (E a a)))
                (assert (forall ((x (_ BitVec 16)) (y (_ BitVec 16)) (d (_ BitVec 16)))
                    (=> (E x y) (E (bvadd x d) (bvadd y d)))))
                (assert (forall ((x (_ BitVec 16)) (y (_ BitVec 16)))
                    (=> (and (E x y) (not (= x y))) false)))
            )", ok, err);
            CHECK_MSG(ok, err);
            BitIc3Result r_eq = ChcBitIc3::solve(prob_eq);
            CHECK_MSG(r_eq.status == LBool::SAT, "4c word-eq expected sat, got " + r_eq.reason_unknown);
            CHECK_MSG(ChcVerifier::verify_solution(prob_eq, r_eq.solution, verr), verr);
        }

        // 4d. Global uninterpreted constant rejected cleanly
        ChcProblem prob_bg = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-const k (_ BitVec 8))
            (declare-fun G ((_ BitVec 8)) Bool)
            (assert (G k))
            (assert (forall ((x (_ BitVec 8))) (=> (and (G x) (not (= x k))) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        CHECK(!ChcBitIc3::is_applicable(prob_bg));

        // 4e. Pre-cancelled TimeoutHandler returns UNKNOWN promptly
        TimeoutHandler cancelled;
        cancelled.request_cancel();
        BitIc3Result r_can = ChcBitIc3::solve(prob32, {}, &cancelled);
        CHECK(r_can.status == LBool::UNKNOWN);
        CHECK(r_can.reason_unknown == "cancelled");
    }

    std::cout << "[PASS] test_bit_ic3_native_engine\n";
    ++g_passed;
}

// =========================================================================
// GSpacer Global Guidance Tests (Anti-Unification, ConvexClosure, Subsume, Conjecture)
// =========================================================================

void test_gspacer_anti_unification_and_clustering() {
    Theory th;
    th.set_logic(Logics::all_logic());

    TermVariable* x = th.create_term_variable("x", th.int_sort());
    TermVariable* y = th.create_term_variable("y", th.int_sort());
    TermVariable* g = th.create_term_variable("g", th.bool_sort());
    TermVariable* rx = th.create_term_variable("rx", th.real_sort());
    TermVariable* ry = th.create_term_variable("ry", th.real_sort());

    Sort* i2[2] = {th.int_sort(), th.int_sort()};
    Sort* r2[2] = {th.real_sort(), th.real_sort()};
    FunctionSymbol* leq_i = th.get_function("<=", i2);
    FunctionSymbol* lt_i = th.get_function("<", i2);
    FunctionSymbol* lt_r = th.get_function("<", r2);
    FunctionSymbol* leq_r = th.get_function("<=", r2);
    FunctionSymbol* add_i = th.get_function("+", i2);
    FunctionSymbol* mul_i = th.get_function("*", i2);

    // 1. Structural anti-unification of guarded linear Int clauses:
    //    (or g (<= (+ x (* 2 y)) 10)) vs (or g (<= (+ x (* 2 y)) 20))
    {
        Term* lhs = th.term(add_i, x, th.term(mul_i, th.numeral(2, th.int_sort()), y));
        Term* c1 = th.mk_or(g, th.term(leq_i, lhs, th.numeral(10, th.int_sort())));
        Term* c2 = th.mk_or(g, th.term(leq_i, lhs, th.numeral(20, th.int_sort())));
        AntiUnifyResult au = anti_unify_terms(th, c1, c2);
        CHECK(au.ok);
        CHECK(au.placeholders.size() == 1);
        CHECK(au.subst_a.size() == 1 && au.subst_a[0] == Rational::value_of(10));
        CHECK(au.subst_b.size() == 1 && au.subst_b[0] == Rational::value_of(20));

        // Shared differing constant pair reuses the same placeholder variable
        Term* d1 = th.mk_and(th.term(leq_i, x, th.numeral(5, th.int_sort())),
                             th.term(leq_i, y, th.numeral(5, th.int_sort())));
        Term* d2 = th.mk_and(th.term(leq_i, x, th.numeral(7, th.int_sort())),
                             th.term(leq_i, y, th.numeral(7, th.int_sort())));
        AntiUnifyResult au_shared = anti_unify_terms(th, d1, d2);
        CHECK(au_shared.ok);
        CHECK(au_shared.placeholders.size() == 1);

        // Structurally incompatible clauses must fail anti-unification
        Term* bad = th.mk_and(g, th.term(leq_i, lhs, th.numeral(20, th.int_sort())));
        AntiUnifyResult au_bad = anti_unify_terms(th, c1, bad);
        CHECK(!au_bad.ok);
    }

    // 2. Structural anti-unification over Real rational constants (1/2 vs 1/4)
    {
        Term* r1 = th.mk_or(g, th.term(leq_r, rx, th.constant(Rational::value_of(1, 2), th.real_sort())));
        Term* r2t = th.mk_or(g, th.term(leq_r, rx, th.constant(Rational::value_of(1, 4), th.real_sort())));
        AntiUnifyResult au = anti_unify_terms(th, r1, r2t);
        CHECK(au.ok);
        CHECK(au.placeholders.size() == 1);
        CHECK(au.subst_a[0] == Rational::value_of(1, 2));
        CHECK(au.subst_b[0] == Rational::value_of(1, 4));
    }

    // 3. Canonical decomposition: Int strict tightening, Real strict `<`, duplicate-LHS tightening,
    //    and static contradiction detection
    {
        // `2*x < 4` over Int => `x <= 1`; duplicate `x <= 5` is subsumed by `x <= 1`
        Term* two_x = th.term(mul_i, th.numeral(2, th.int_sort()), x);
        std::vector<Term*> lits{
            th.term(lt_i, two_x, th.numeral(4, th.int_sort())),
            th.term(leq_i, x, th.numeral(5, th.int_sort())),
        };
        std::vector<NormAtom> atoms;
        CHECK(decompose_cube_atoms(lits, atoms));
        CHECK(atoms.size() == 1);
        CHECK(atoms[0].kind == GuideAtomKind::LinLeq);
        CHECK(atoms[0].is_int);
        CHECK(atoms[0].rhs == Rational::one());

        // Real strict inequality `<` preserved as LinLt with exact rational RHS
        std::vector<Term*> rlits{
            th.term(lt_r, rx, th.constant(Rational::value_of(3, 4), th.real_sort())),
            th.term(lt_r, ry, th.constant(Rational::value_of(1, 2), th.real_sort())),
        };
        std::vector<NormAtom> ratoms;
        CHECK(decompose_cube_atoms(rlits, ratoms));
        CHECK(ratoms.size() == 2);
        CHECK(ratoms[0].kind == GuideAtomKind::LinLt && !ratoms[0].is_int);
        CHECK(ratoms[1].kind == GuideAtomKind::LinLt && !ratoms[1].is_int);

        // Static contradiction: `2*x = 1` over Int
        std::vector<Term*> bad_eq{th.mk_eq(two_x, th.numeral(1, th.int_sort()))};
        std::vector<NormAtom> bad_atoms;
        CHECK(!decompose_cube_atoms(bad_eq, bad_atoms));

        // Static contradiction: `x = 1 /\ x = 2`
        std::vector<Term*> bad_eq2{
            th.mk_eq(x, th.numeral(1, th.int_sort())),
            th.mk_eq(x, th.numeral(2, th.int_sort())),
        };
        CHECK(!decompose_cube_atoms(bad_eq2, bad_atoms));

        // Regression: 0-arity uninterpreted background constants, ground UFs, and
        // ground-false / ground-true mod/div literals must be handled soundly!
        FunctionSymbol* bg_flag_fn = th.declare_fun("bg_flag", {}, th.bool_sort());
        FunctionSymbol* bg_k_fn = th.declare_fun("bg_k", {}, th.int_sort());
        Sort* i1[1] = {th.int_sort()};
        FunctionSymbol* uf_f_fn = th.declare_fun("uf_f", i1, th.int_sort());
        FunctionSymbol* mod_i = th.get_function("mod", i2);
        FunctionSymbol* div_i = th.get_function("div", i2);

        Term* bg_flag = th.term(bg_flag_fn);
        Term* bg_k = th.term(bg_k_fn);
        Term* bg_k_eq_1 = th.mk_eq(bg_k, th.numeral(1, th.int_sort()));
        Term* uf_eq = th.mk_eq(th.term(uf_f_fn, th.numeral(0, th.int_sort())),
                               th.numeral(1, th.int_sort()));
        Term* x_eq_5 = th.mk_eq(x, th.numeral(5, th.int_sort()));

        // 0-arity Bool background constant must NEVER be dropped
        CHECK(!eval_closed_bool(bg_flag).has_value());
        std::vector<NormAtom> bg_atoms;
        std::vector<Term*> lits_bg_bool{bg_flag, x_eq_5};
        CHECK(decompose_cube_atoms(lits_bg_bool, bg_atoms));
        CHECK(bg_atoms.size() == 2);

        // 0-arity Int background constant equality must NEVER be dropped
        CHECK(!eval_closed_bool(bg_k_eq_1).has_value());
        std::vector<Term*> lits_bg_int{bg_k_eq_1, x_eq_5};
        CHECK(decompose_cube_atoms(lits_bg_int, bg_atoms));
        CHECK(bg_atoms.size() == 2);

        // Ground UF equality must NEVER be dropped
        CHECK(!eval_closed_bool(uf_eq).has_value());
        std::vector<Term*> lits_uf{uf_eq, x_eq_5};
        CHECK(decompose_cube_atoms(lits_uf, bg_atoms));
        CHECK(bg_atoms.size() == 2);

        // Ground-false `(= (mod 3 2) 0)` must be detected as a contradiction, never dropped!
        Term* mod_false = th.mk_eq(
            th.term(mod_i, th.numeral(3, th.int_sort()), th.numeral(2, th.int_sort())),
            th.numeral(0, th.int_sort()));
        CHECK(eval_closed_bool(mod_false) == std::optional<bool>(false));
        std::vector<Term*> lits_mod_false{mod_false, x_eq_5};
        CHECK(!decompose_cube_atoms(lits_mod_false, bg_atoms));

        // Explicit `false` literal must also return false
        std::vector<Term*> lits_false{th.false_term(), x_eq_5};
        CHECK(!decompose_cube_atoms(lits_false, bg_atoms));

        // Provably closed tautologies (`(= (mod (- 204) 2) 0)`, `(<= (- 13) (div (- 11) 10))`)
        // with zero uninterpreted symbols ARE safely dropped
        Term* mod_true = th.mk_eq(
            th.term(mod_i, th.constant(Rational::value_of(-204), th.int_sort()),
                    th.numeral(2, th.int_sort())),
            th.numeral(0, th.int_sort()));
        Term* div_true = th.term(
            leq_i, th.constant(Rational::value_of(-13), th.int_sort()),
            th.term(div_i, th.constant(Rational::value_of(-11), th.int_sort()),
                    th.numeral(10, th.int_sort())));
        CHECK(eval_closed_bool(mod_true) == std::optional<bool>(true));
        CHECK(eval_closed_bool(div_true) == std::optional<bool>(true));
        std::vector<Term*> lits_taut{mod_true, div_true, x_eq_5};
        CHECK(decompose_cube_atoms(lits_taut, bg_atoms));
        CHECK(bg_atoms.size() == 1 && bg_atoms[0].kind == GuideAtomKind::LinEq);

        // Unspecified mod-by-zero must remain Opaque (neither dropped nor assumed false)
        Term* mod_zero = th.mk_eq(
            th.term(mod_i, th.numeral(5, th.int_sort()), th.numeral(0, th.int_sort())),
            th.numeral(0, th.int_sort()));
        CHECK(!eval_closed_bool(mod_zero).has_value());
        std::vector<Term*> lits_mod_zero{mod_zero, x_eq_5};
        CHECK(decompose_cube_atoms(lits_mod_zero, bg_atoms));
        CHECK(bg_atoms.size() == 2);
    }

    std::cout << "[PASS] test_gspacer_anti_unification_and_clustering\n";
    ++g_passed;
}

void test_gspacer_convex_closure_and_subsume() {
    // 1. Exact rational RREF affine hull on 1D collinear points in Q^3
    {
        std::vector<std::vector<Rational>> pts = {
            {Rational::value_of(-1001), Rational::value_of(2000), Rational::value_of(5)},
            {Rational::value_of(-1000), Rational::value_of(1998), Rational::value_of(5)},
            {Rational::value_of(-999), Rational::value_of(1996), Rational::value_of(5)},
        };
        ConvexClosureResult cc = ConvexClosure::compute(pts);
        CHECK(cc.valid);
        CHECK(cc.dim == 3);
        CHECK(cc.affine_dim == 1);
        CHECK(cc.affine_eqs.size() == 2);
        CHECK(cc.param_ray_cones.size() == 1);
        // Verify every input point satisfies every discovered affine equality exactly!
        for (const auto& eq : cc.affine_eqs) {
            for (const auto& p : pts) {
                Rational lhs = Rational::zero();
                for (size_t j = 0; j < 3; ++j) lhs = lhs.add(eq.coeffs[j].mul(p[j]));
                CHECK(lhs == eq.rhs);
            }
        }
    }

    // 2. Exact 2D planar affine hull + 2D convex hull + ray-filtered polyhedral cone in Q^3
    {
        // Points on plane v_0 + v_1 - v_2 = -1: (0,0,1), (1,0,2), (1,1,3), (2,1,4), (2,2,5)
        std::vector<std::vector<Rational>> pts = {
            {Rational::value_of(0), Rational::value_of(0), Rational::value_of(1)},
            {Rational::value_of(1), Rational::value_of(0), Rational::value_of(2)},
            {Rational::value_of(1), Rational::value_of(1), Rational::value_of(3)},
            {Rational::value_of(2), Rational::value_of(1), Rational::value_of(4)},
            {Rational::value_of(2), Rational::value_of(2), Rational::value_of(5)},
        };
        ConvexClosureResult cc = ConvexClosure::compute(pts);
        CHECK(cc.valid);
        CHECK(cc.affine_dim == 2);
        CHECK(cc.affine_eqs.size() == 1);
        for (const auto& p : pts) {
            Rational val = cc.affine_eqs[0].coeffs[0].mul(p[0])
                               .add(cc.affine_eqs[0].coeffs[1].mul(p[1]))
                               .add(cc.affine_eqs[0].coeffs[2].mul(p[2]));
            CHECK(val == cc.affine_eqs[0].rhs);
        }
        // 2D hull has bounding facets and ray cone filters out the advancing front walls!
        CHECK(cc.param_hull_ineqs.size() >= 4);
        CHECK(!cc.param_ray_cones.empty());
        CHECK(cc.param_ray_cones[0].size() < cc.param_hull_ineqs.size());
    }

    // 3. Exact non-integer LRA rational affine hull: (1/2, 3/4), (1/4, 7/8), (1/8, 15/16)
    //    Exact affine equality: v_0 + 2*v_1 = 2
    {
        std::vector<std::vector<Rational>> pts = {
            {Rational::value_of(1, 2), Rational::value_of(3, 4)},
            {Rational::value_of(1, 4), Rational::value_of(7, 8)},
            {Rational::value_of(1, 8), Rational::value_of(15, 16)},
        };
        ConvexClosureResult cc = ConvexClosure::compute(pts);
        CHECK(cc.valid);
        CHECK(cc.affine_dim == 1);
        CHECK(cc.affine_eqs.size() == 1);
        CHECK(cc.affine_eqs[0].coeffs[0] == Rational::one());
        CHECK(cc.affine_eqs[0].coeffs[1] == Rational::two());
        CHECK(cc.affine_eqs[0].rhs == Rational::two());
    }

    // 4. End-to-end ChcGlobalGuide cluster -> Subsume (LIA opposite-drift, LRA zero-limit,
    //    and coefficient-varying SupportCluster)
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun Inv (Int Int) Bool)
            (declare-fun RInv (Real Real) Bool)
            (assert (Inv 0 5000))
            (assert (RInv 0.0 1.0))
            (assert (forall ((x Int) (y Int)) (=> (and (Inv x y) (< x 0)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);

        ChcGlobalGuide guide(prob);
        uint32_t inv_id = 0;
        uint32_t rinv_id = 1;
        for (const RelSym& r : prob.rels) {
            if (r.name == "Inv") inv_id = r.id;
            if (r.name == "RInv") rinv_id = r.id;
        }
        TermVariable* x = prob.rels[inv_id].canonical_params[0];
        TermVariable* y = prob.rels[inv_id].canonical_params[1];
        Sort* i2[2] = {th.int_sort(), th.int_sort()};
        FunctionSymbol* leq_i = th.get_function("<=", i2);
        FunctionSymbol* geq_i = th.get_function(">=", i2);
        FunctionSymbol* add_i = th.get_function("+", i2);
        FunctionSymbol* mul_i = th.get_function("*", i2);

        // 4a. Opposite-drift cluster: (x <= 5001 /\ y >= 5002), (x <= 5002 /\ y >= 5003), (x <= 5003 /\ y >= 5004)
        std::vector<GuidanceCandidate> cands;
        for (int64_t k = 5001; k <= 5003; ++k) {
            std::vector<Term*> cube{
                th.term(leq_i, x, th.numeral(k, th.int_sort())),
                th.term(geq_i, y, th.numeral(k + 1, th.int_sort())),
            };
            cands.clear();
            guide.observe_lemma(inv_id, static_cast<uint32_t>(k - 5000), cube, cube, {}, cands);
        }
        CHECK(!cands.empty());
        bool found_affine_diff = false;
        for (const auto& c : cands) {
            if (std::string(c.origin_tag) == "subsume-affine") {
                // Must eliminate parameter and produce `x - y <= -1` (single relational lit!)
                CHECK(c.cube_lits.size() == 1);
                found_affine_diff = true;
            }
        }
        CHECK(found_affine_diff);

        // 4b. LRA shrinking-to-zero drift: (rx - ry > 1/2), (rx - ry > 1/4), (rx - ry > 1/8)
        TermVariable* rx = prob.rels[rinv_id].canonical_params[0];
        TermVariable* ry = prob.rels[rinv_id].canonical_params[1];
        Sort* r2[2] = {th.real_sort(), th.real_sort()};
        FunctionSymbol* gt_r = th.get_function(">", r2);
        FunctionSymbol* sub_r = th.get_function("-", r2);
        Term* diff_r = th.term(sub_r, rx, ry);
        std::vector<GuidanceCandidate> rcands;
        for (int64_t den : {2, 4, 8}) {
            std::vector<Term*> rcube{
                th.term(gt_r, diff_r, th.constant(Rational::value_of(1, den), th.real_sort())),
            };
            rcands.clear();
            guide.observe_lemma(rinv_id, 1, rcube, rcube, {}, rcands);
        }
        bool found_zero_limit = false;
        for (const auto& c : rcands) {
            if (std::string(c.origin_tag) == "subsume-zero-limit") found_zero_limit = true;
        }
        CHECK(found_zero_limit);

        // 4c. Coefficient-varying SupportCluster: x + y <= 10, x + 2*y <= 15, x + 3*y <= 20 => y <= 5
        std::vector<GuidanceCandidate> scands;
        for (int64_t k = 1; k <= 3; ++k) {
            Term* lhs = th.term(add_i, x, th.term(mul_i, th.numeral(k, th.int_sort()), y));
            std::vector<Term*> scube{
                th.term(leq_i, lhs, th.numeral(5 + 5 * k, th.int_sort())),
            };
            scands.clear();
            guide.observe_lemma(inv_id, static_cast<uint32_t>(k), scube, scube, {}, scands);
        }
        bool found_support_ray = false;
        for (const auto& c : scands) {
            if (std::string(c.origin_tag) == "support-ray-alone") found_support_ray = true;
        }
        CHECK(found_support_ray);
    }

    std::cout << "[PASS] test_gspacer_convex_closure_and_subsume\n";
    ++g_passed;
}

void test_gspacer_spacer_ablation_lia_lra_and_soundness() {
    auto solve_with_cfg = [](const std::string& smt2, bool use_gg, LBool expected, const std::string& label) {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, smt2, ok, err);
        CHECK_MSG(ok, label + " parse: " + err);
        SpacerConfig sc;
        sc.use_global_guidance = use_gg;
        sc.max_level = 32;
        sc.max_pobs = 2000;
        TimeoutHandler tmo;
        tmo.set_timeout_ms(3000);
        SpacerResult r = ChcSpacer::solve(prob, sc, &tmo);
        CHECK_MSG(r.status == expected,
                  label + " (gg=" + std::string(use_gg ? "on" : "off") + ") expected " +
                      std::string(lbool_to_string(expected)) + " got " +
                      std::string(lbool_to_string(r.status)) + " [" + r.reason_unknown + "]");
        std::string verr;
        if (expected == LBool::SAT) {
            CHECK_MSG(ChcVerifier::verify_solution(prob, r.solution, verr), label + " verify: " + verr);
        } else if (expected == LBool::UNSAT) {
            CHECK_MSG(ChcVerifier::verify_counterexample(prob, r.cex, verr), label + " cex: " + verr);
        }
    };

    // 1. Multi-phase loop (s_split_01 pattern): ablation off => UNKNOWN, on => SAT!
    const std::string multi_phase_smt = R"(
        (set-logic HORN)
        (declare-fun inv (Int Int) Bool)
        (declare-fun fail () Bool)
        (assert (forall ((a Int) (b Int)) (=> (and (= a 0) (= b 5000)) (inv a b))))
        (assert (forall ((a Int) (b Int) (c Int) (d Int))
            (=> (and (inv a b) (= c (+ a 1)) (= d (ite (>= a 5000) (+ b 1) b))) (inv c d))))
        (assert (forall ((a Int) (b Int))
            (=> (and (inv a b) (= a 10000) (not (= a b))) fail)))
        (assert (=> fail false))
    )";
    solve_with_cfg(multi_phase_smt, /*use_gg=*/false, LBool::UNKNOWN, "gspacer_multi_phase_ablation_off");
    solve_with_cfg(multi_phase_smt, /*use_gg=*/true, LBool::SAT, "gspacer_multi_phase_ablation_on");

    // 2. Coupled-slope loop (s_mutants_05 pattern): ablation off => UNKNOWN, on => SAT!
    const std::string coupled_slope_smt = R"(
        (set-logic HORN)
        (declare-fun itp (Int Int) Bool)
        (assert (forall ((a Int) (b Int)) (=> (and (= a 0) (> b a)) (itp a b))))
        (assert (forall ((a Int) (b Int) (c Int) (d Int))
            (=> (and (itp a b) (= c (+ a 1)) (= d (+ b 2))) (itp c d))))
        (assert (forall ((a Int) (b Int)) (=> (and (itp a b) (> a 1000) (<= b 2000)) false)))
    )";
    solve_with_cfg(coupled_slope_smt, /*use_gg=*/false, LBool::UNKNOWN, "gspacer_coupled_slope_off");
    solve_with_cfg(coupled_slope_smt, /*use_gg=*/true, LBool::SAT, "gspacer_coupled_slope_on");

    // 3. Multi-relation 3-phase sequential loop (FUN -> SAD -> WEE):
    //    preprocessed + ChcSpacer ablation off => UNKNOWN, on => SAT (back-translated & verified)!
    const std::string three_phase_smt = R"(
        (set-logic HORN)
        (declare-fun FUN (Int Int Int) Bool)
        (declare-fun SAD (Int Int Int) Bool)
        (declare-fun WEE (Int Int Int) Bool)
        (assert (forall ((a Int) (b Int) (c Int)) (=> (and (= a 0) (= b 0) (> c 0)) (FUN a b c))))
        (assert (forall ((a Int) (b Int) (c Int) (d Int) (e Int))
            (=> (and (FUN a b e) (< b e) (= c (+ a 1)) (= d (+ b 1))) (FUN c d e))))
        (assert (forall ((a Int) (b Int) (e Int))
            (=> (and (FUN a b e) (>= b e)) (SAD a 0 e))))
        (assert (forall ((a Int) (b Int) (c Int) (d Int) (e Int))
            (=> (and (SAD a b e) (< b e) (= c (+ a 1)) (= d (+ b 1))) (SAD c d e))))
        (assert (forall ((a Int) (b Int) (e Int))
            (=> (and (SAD a b e) (>= b e)) (WEE a 0 e))))
        (assert (forall ((a Int) (b Int) (c Int) (d Int) (e Int))
            (=> (and (WEE a b e) (< b e) (= c (+ a 1)) (= d (+ b 1))) (WEE c d e))))
        (assert (forall ((a Int) (b Int) (c Int))
            (=> (and (WEE a b c) (< a (* 3 c)) (>= b c)) false)))
    )";
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, three_phase_smt, ok, err);
        CHECK_MSG(ok, err);
        PreprocResult pr = ChcPreprocessor::run(prob);
        CHECK(!pr.solved_trivially_sat && !pr.solved_trivially_unsat && pr.problem != nullptr);

        SpacerConfig sc_on;
        sc_on.use_global_guidance = true;
        sc_on.max_level = 32;
        sc_on.max_pobs = 2000;
        TimeoutHandler tmo;
        tmo.set_timeout_ms(3000);
        SpacerResult r_on = ChcSpacer::solve(*pr.problem, sc_on, &tmo);
        CHECK_MSG(r_on.status == LBool::SAT, "gspacer_three_phase_chain: " + r_on.reason_unknown);
        ChcSolution orig_sol = pr.back_translators.translate_solution(th, std::move(r_on.solution));
        std::string verr;
        CHECK_MSG(ChcVerifier::verify_solution(prob, orig_sol, verr), verr);
    }

    // 4. LRA-Lin rational-coefficient multi-phase loop (fractional step 1/2, threshold 500.0):
    //    ablation off => UNKNOWN, on => SAT!
    const std::string lra_multi_phase_smt = R"(
        (set-logic HORN)
        (declare-fun rinv (Real Real) Bool)
        (assert (forall ((x Real) (y Real)) (=> (and (= x 0.0) (= y 500.5)) (rinv x y))))
        (assert (forall ((x Real) (y Real) (nx Real) (ny Real))
            (=> (and (rinv x y) (= nx (+ x 0.5)) (= ny (ite (>= x 500.0) (+ y 0.5) y)))
                (rinv nx ny))))
        (assert (forall ((x Real) (y Real))
            (=> (and (rinv x y) (= x 1000.5) (or (< y x) (> y (+ x 0.5)))) false)))
    )";
    solve_with_cfg(lra_multi_phase_smt, /*use_gg=*/false, LBool::UNKNOWN, "gspacer_lra_multi_phase_off");
    solve_with_cfg(lra_multi_phase_smt, /*use_gg=*/true, LBool::SAT, "gspacer_lra_multi_phase_on");

    // 5. LRA-Lin rational averaging with strict `<` / `>` (x' = (x + y)/2, y' = y)
    const std::string lra_avg_smt = R"(
        (set-logic HORN)
        (declare-fun avg (Real Real) Bool)
        (assert (forall ((x Real) (y Real)) (=> (and (< x y) (= y 10.0)) (avg x y))))
        (assert (forall ((x Real) (y Real) (nx Real))
            (=> (and (avg x y) (= nx (* 0.5 (+ x y)))) (avg nx y))))
        (assert (forall ((x Real) (y Real)) (=> (and (avg x y) (> x y)) false)))
    )";
    solve_with_cfg(lra_avg_smt, /*use_gg=*/true, LBool::SAT, "gspacer_lra_rational_averaging");

    // 6. Soundness on UNSAT benchmark with Global Guidance active (may-POBs never hide or forge CEX)
    const std::string unsat_loop_smt = R"(
        (set-logic HORN)
        (declare-fun bad (Int Int) Bool)
        (assert (bad 0 0))
        (assert (forall ((x Int) (y Int))
            (=> (and (bad x y) (< x 6)) (bad (+ x 1) (+ y 2)))))
        (assert (forall ((x Int) (y Int))
            (=> (and (bad x y) (= x 6) (= y 12)) false)))
    )";
    solve_with_cfg(unsat_loop_smt, /*use_gg=*/true, LBool::UNSAT, "gspacer_unsat_soundness");

    // 7. Soundness with 0-arity uninterpreted background constant + nested ITE transitions
    //    (verifies model_resolve_ites, project_cube_mbp, and shrink_and_absorb preserve bg symbols)
    //    Trace: (0,k) -> (1,k+1) -> (2,k+1) -> (3,k+2) -> (4,k+3), so y=k+3 is UNSAT and y=k+4 is SAT.
    const std::string bg_const_unsat_smt = R"(
        (set-logic HORN)
        (declare-fun k () Int)
        (declare-fun inv (Int Int) Bool)
        (assert (forall ((x Int)) (=> (= x 0) (inv x k))))
        (assert (forall ((x Int) (y Int))
            (=> (and (inv x y) (< x 4))
                (inv (+ x 1) (ite (ite (< x 2) (= y k) true) (+ y 1) y)))))
        (assert (forall ((x Int) (y Int))
            (=> (and (inv x y) (= x 4) (= y (+ k 3))) false)))
    )";
    solve_with_cfg(bg_const_unsat_smt, /*use_gg=*/true, LBool::UNSAT, "gspacer_bg_const_unsat");

    const std::string bg_const_sat_smt = R"(
        (set-logic HORN)
        (declare-fun k () Int)
        (declare-fun inv (Int Int) Bool)
        (assert (forall ((x Int)) (=> (= x 0) (inv x k))))
        (assert (forall ((x Int) (y Int))
            (=> (and (inv x y) (< x 4))
                (inv (+ x 1) (ite (ite (< x 2) (= y k) true) (+ y 1) y)))))
        (assert (forall ((x Int) (y Int))
            (=> (and (inv x y) (= x 4) (= y (+ k 4))) false)))
    )";
    solve_with_cfg(bg_const_sat_smt, /*use_gg=*/true, LBool::SAT, "gspacer_bg_const_sat");

    std::cout << "[PASS] test_gspacer_spacer_ablation_lia_lra_and_soundness\n";
    ++g_passed;
}

// =========================================================================
// k-Induction (ChcKind) and Transition Power Abstraction (ChcTpa) Tests
// =========================================================================

void test_tpa_and_kind_engines() {
    // 1. ChcKind: LIA 1-inductive safe (without aux invariants) & Karr/interval strengthened safe
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err, verr;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun Inv (Int) Bool)
            (assert (Inv 1))
            (assert (forall ((x Int)) (=> (Inv x) (Inv (+ x 2)))))
            (assert (forall ((x Int)) (=> (and (Inv x) (<= x 0)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        KindConfig cfg;
        cfg.use_karr_invariants = false;
        cfg.use_interval_bounds = false;
        KindResult kr = ChcKind::solve(prob, cfg);
        CHECK_MSG(kr.status == LBool::SAT, "ChcKind LIA 1-inductive failed: " + kr.reason_unknown);
        CHECK(kr.k_reached == 1);
        CHECK_MSG(ChcVerifier::verify_solution(prob, kr.solution, verr), verr);
    }

    // 2. ChcKind: LIA strictly k=2 deterministic functional invariant synthesis (Method 1 W_{k-1})
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err, verr;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun Inv (Int Int) Bool)
            (assert (Inv 0 0))
            (assert (forall ((s Int) (x Int)) (=> (Inv s x) (Inv 1 s))))
            (assert (forall ((s Int) (x Int)) (=> (and (Inv s x) (< x 0)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        KindConfig cfg;
        cfg.use_karr_invariants = false;
        cfg.use_interval_bounds = false;
        KindResult kr = ChcKind::solve(prob, cfg);
        CHECK_MSG(kr.status == LBool::SAT, "ChcKind LIA k=2 functional failed: " + kr.reason_unknown);
        CHECK(kr.k_reached == 2);
        CHECK_MSG(ChcVerifier::verify_solution(prob, kr.solution, verr), verr);
    }

    // 3. ChcKind: LIA strictly k=2 NON-DETERMINISTIC synthesis (Method 2 sequential Craig interp)
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err, verr;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun Inv (Int Int) Bool)
            (assert (Inv 0 0))
            (assert (forall ((s Int) (x Int) (sp Int) (xp Int))
                (=> (and (Inv s x) (>= sp 1) (>= xp s)) (Inv sp xp))))
            (assert (forall ((s Int) (x Int)) (=> (and (Inv s x) (< x 0)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        KindConfig cfg;
        cfg.use_karr_invariants = false;
        cfg.use_interval_bounds = false;
        KindResult kr = ChcKind::solve(prob, cfg);
        CHECK_MSG(kr.status == LBool::SAT, "ChcKind LIA k=2 non-det failed: " + kr.reason_unknown);
        CHECK(kr.k_reached == 2);
        CHECK_MSG(ChcVerifier::verify_solution(prob, kr.solution, verr), verr);
    }

    // 4. ChcKind: LRA safe (Karr + k-induction) and LRA unsafe (verified CEX)
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err, verr;
        ChcProblem safe_lra = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun Inv (Real Real) Bool)
            (assert (Inv 0.0 1.0))
            (assert (forall ((x Real) (y Real))
                (=> (Inv x y) (Inv (+ x 0.5) (+ y 0.5)))))
            (assert (forall ((x Real) (y Real))
                (=> (and (Inv x y) (<= y x)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        KindResult kr = ChcKind::solve(safe_lra);
        CHECK_MSG(kr.status == LBool::SAT, "ChcKind LRA safe failed: " + kr.reason_unknown);
        CHECK_MSG(ChcVerifier::verify_solution(safe_lra, kr.solution, verr), verr);
    }
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err, verr;
        ChcProblem unsafe_lra = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun InvU (Real) Bool)
            (assert (InvU 0.0))
            (assert (forall ((x Real)) (=> (InvU x) (InvU (+ x 0.5)))))
            (assert (forall ((x Real)) (=> (and (InvU x) (>= x 2.0)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        KindResult ur = ChcKind::solve(unsafe_lra);
        CHECK_MSG(ur.status == LBool::UNSAT, "ChcKind LRA unsafe failed: " + ur.reason_unknown);
        CHECK(ur.k_reached == 4);
        CHECK_MSG(ChcVerifier::verify_counterexample(unsafe_lra, ur.cex, verr), verr);
    }

    // 5. ChcKind: BV8 safe (k=1 and strictly k=2 functional W_{k-1}) and BV8 unsafe
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err, verr;
        ChcProblem bv_k1 = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun InvBv1 ((_ BitVec 8)) Bool)
            (assert (InvBv1 (_ bv0 8)))
            (assert (forall ((x (_ BitVec 8)))
                (=> (InvBv1 x) (InvBv1 (bvand (bvadd x (_ bv2 8)) (_ bv254 8))))))
            (assert (forall ((x (_ BitVec 8)))
                (=> (and (InvBv1 x) (= (bvand x (_ bv1 8)) (_ bv1 8))) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        KindResult kr1 = ChcKind::solve(bv_k1);
        CHECK_MSG(kr1.status == LBool::SAT, "ChcKind BV8 k=1 failed: " + kr1.reason_unknown);
        CHECK_MSG(ChcVerifier::verify_solution(bv_k1, kr1.solution, verr), verr);
    }
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err, verr;
        ChcProblem bv_k2 = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun InvBv2 ((_ BitVec 8) (_ BitVec 8)) Bool)
            (assert (InvBv2 (_ bv0 8) (_ bv0 8)))
            (assert (forall ((s (_ BitVec 8)) (x (_ BitVec 8)))
                (=> (InvBv2 s x) (InvBv2 (_ bv1 8) s))))
            (assert (forall ((s (_ BitVec 8)) (x (_ BitVec 8)))
                (=> (and (InvBv2 s x) (= x (_ bv255 8))) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        KindConfig cfg2;
        cfg2.use_karr_invariants = false;
        cfg2.use_interval_bounds = false;
        KindResult kr2 = ChcKind::solve(bv_k2, cfg2);
        CHECK_MSG(kr2.status == LBool::SAT, "ChcKind BV8 k=2 failed: " + kr2.reason_unknown);
        CHECK(kr2.k_reached == 2);
        CHECK_MSG(ChcVerifier::verify_solution(bv_k2, kr2.solution, verr), verr);
    }
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err, verr;
        ChcProblem bv_unsafe = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun InvBvU ((_ BitVec 8)) Bool)
            (assert (InvBvU (_ bv0 8)))
            (assert (forall ((x (_ BitVec 8)))
                (=> (InvBvU x) (InvBvU (bvadd x (_ bv1 8))))))
            (assert (forall ((x (_ BitVec 8)))
                (=> (and (InvBvU x) (= x (_ bv5 8))) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        KindResult bu = ChcKind::solve(bv_unsafe);
        CHECK_MSG(bu.status == LBool::UNSAT, "ChcKind BV8 unsafe failed: " + bu.reason_unknown);
        CHECK(bu.k_reached == 5);
        CHECK_MSG(ChcVerifier::verify_counterexample(bv_unsafe, bu.cex, verr), verr);
    }

    // 6. ChcKind: Pure Bool safe & unsafe
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err, verr;
        ChcProblem bool_safe = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun SB (Bool Bool) Bool)
            (assert (SB true false))
            (assert (forall ((a Bool) (b Bool)) (=> (SB a b) (SB (not a) (not b)))))
            (assert (forall ((a Bool) (b Bool)) (=> (and (SB a b) (= a b)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        KindResult bs = ChcKind::solve(bool_safe);
        CHECK_MSG(bs.status == LBool::SAT, "ChcKind Bool safe failed: " + bs.reason_unknown);
        CHECK_MSG(ChcVerifier::verify_solution(bool_safe, bs.solution, verr), verr);
    }
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err, verr;
        ChcProblem bool_unsafe = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun SU (Bool Bool) Bool)
            (assert (SU false false))
            (assert (forall ((a Bool) (b Bool)) (=> (SU a b) (SU true a))))
            (assert (forall ((a Bool) (b Bool)) (=> (and (SU a b) a b) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        KindResult bu = ChcKind::solve(bool_unsafe);
        CHECK_MSG(bu.status == LBool::UNSAT, "ChcKind Bool unsafe failed: " + bu.reason_unknown);
        CHECK(bu.k_reached == 2);
        CHECK_MSG(ChcVerifier::verify_counterexample(bool_unsafe, bu.cex, verr), verr);
    }

    // 7. Multi-relation linear chains & cycles + 0-ary `fail` sink in BOTH ChcKind and ChcTpa
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err, verr;
        ChcProblem chain_safe = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun P (Int) Bool)
            (declare-fun Q (Int) Bool)
            (declare-fun fail () Bool)
            (assert (P 0))
            (assert (forall ((x Int)) (=> (P x) (Q (+ x 1)))))
            (assert (forall ((x Int)) (=> (Q x) (P (+ x 1)))))
            (assert (forall ((x Int)) (=> (and (Q x) (<= x 0)) fail)))
            (assert (=> fail false))
        )", ok, err);
        CHECK_MSG(ok, err);
        KindResult kr = ChcKind::solve(chain_safe);
        CHECK_MSG(kr.status == LBool::SAT, "ChcKind multi-rel cycle safe failed: " + kr.reason_unknown);
        CHECK_MSG(ChcVerifier::verify_solution(chain_safe, kr.solution, verr), verr);

        TpaResult tr = ChcTpa::solve(chain_safe);
        CHECK_MSG(tr.status == LBool::SAT, "ChcTpa multi-rel cycle safe failed: " + tr.reason_unknown);
        CHECK_MSG(ChcVerifier::verify_solution(chain_safe, tr.solution, verr), verr);
    }
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err, verr;
        ChcProblem chain_unsafe = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun P2 (Int) Bool)
            (declare-fun Q2 (Int) Bool)
            (assert (P2 0))
            (assert (forall ((x Int)) (=> (P2 x) (Q2 (+ x 1)))))
            (assert (forall ((x Int)) (=> (Q2 x) (P2 (+ x 1)))))
            (assert (forall ((x Int)) (=> (and (Q2 x) (= x 5)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        KindResult ku = ChcKind::solve(chain_unsafe);
        CHECK_MSG(ku.status == LBool::UNSAT, "ChcKind multi-rel cycle unsafe failed: " + ku.reason_unknown);
        CHECK_MSG(ChcVerifier::verify_counterexample(chain_unsafe, ku.cex, verr), verr);

        TpaResult tu = ChcTpa::solve(chain_unsafe);
        CHECK_MSG(tu.status == LBool::UNSAT, "ChcTpa multi-rel cycle unsafe failed: " + tu.reason_unknown);
        CHECK_MSG(ChcVerifier::verify_counterexample(chain_unsafe, tu.cex, verr), verr);
    }

    // 8. ChcTpa: LIA two-phase safe (with 0-ary `fail` sink), LIA pure power interpolation safe & unsafe
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err, verr;
        ChcProblem two_phase = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun inv (Int Int Int) Bool)
            (declare-fun fail () Bool)
            (assert (forall ((a Int) (b Int) (c Int))
                (=> (and (> a 0) (< b 0) (= c 1)) (inv a b c))))
            (assert (forall ((a Int) (b Int) (c Int) (ap Int) (bp Int) (cp Int))
                (=> (and (inv a b c)
                         (= ap (+ a 1))
                         (= bp (+ b 2))
                         (= cp (ite (>= b 0) (* 2 c) c)))
                    (inv ap bp cp))))
            (assert (forall ((a Int) (b Int) (c Int))
                (=> (and (inv a b c) (<= c 1) (>= b a)) fail)))
            (assert (=> fail false))
        )", ok, err);
        CHECK_MSG(ok, err);
        TpaResult tr = ChcTpa::solve(two_phase);
        CHECK_MSG(tr.status == LBool::SAT, "ChcTpa two-phase safe failed: " + tr.reason_unknown);
        CHECK_MSG(ChcVerifier::verify_solution(two_phase, tr.solution, verr), verr);
    }
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err, verr;
        // Pure TPA transition-power synthesis with Karr disabled (forces power interpolation!)
        ChcProblem lia_pow = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun InvPow (Int Int) Bool)
            (assert (InvPow 0 0))
            (assert (forall ((x Int) (y Int))
                (=> (InvPow x y) (InvPow (+ x 1) (+ y 2)))))
            (assert (forall ((x Int) (y Int))
                (=> (and (InvPow x y) (< y x)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        TpaConfig tcfg;
        tcfg.use_karr_invariants = false;
        TpaResult tr2 = ChcTpa::solve(lia_pow, tcfg);
        CHECK_MSG(tr2.status == LBool::SAT, "ChcTpa LIA power safe failed: " + tr2.reason_unknown);
        CHECK_MSG(ChcVerifier::verify_solution(lia_pow, tr2.solution, verr), verr);
    }
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err, verr;
        // Multi-step LIA unsafe through TPA levels 0..3 (Karr disabled)
        ChcProblem lia_unsafe = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun InvU (Int) Bool)
            (assert (InvU 0))
            (assert (forall ((x Int)) (=> (InvU x) (InvU (+ x 1)))))
            (assert (forall ((x Int)) (=> (and (InvU x) (= x 6)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        TpaConfig tcfg;
        tcfg.use_karr_invariants = false;
        TpaResult tu = ChcTpa::solve(lia_unsafe, tcfg);
        CHECK_MSG(tu.status == LBool::UNSAT, "ChcTpa LIA multi-step unsafe failed: " + tu.reason_unknown);
        CHECK(tu.max_level_reached >= 2);
        CHECK_MSG(ChcVerifier::verify_counterexample(lia_unsafe, tu.cex, verr), verr);
    }

    // 9. ChcTpa: LRA safe (with Karr disabled to exercise LRA interpolation) & LRA unsafe
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err, verr;
        ChcProblem lra_safe = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun InvR (Real Real) Bool)
            (assert (InvR 0.0 0.0))
            (assert (forall ((x Real) (y Real))
                (=> (InvR x y) (InvR (+ x 1.5) (+ y 0.5)))))
            (assert (forall ((x Real) (y Real))
                (=> (and (InvR x y) (< x y)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        TpaConfig tcfg;
        tcfg.use_karr_invariants = false;
        TpaResult tr = ChcTpa::solve(lra_safe, tcfg);
        CHECK_MSG(tr.status == LBool::SAT, "ChcTpa LRA safe failed: " + tr.reason_unknown);
        CHECK_MSG(ChcVerifier::verify_solution(lra_safe, tr.solution, verr), verr);
    }
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err, verr;
        ChcProblem lra_unsafe = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun InvRU (Real) Bool)
            (assert (InvRU 0.0))
            (assert (forall ((x Real)) (=> (InvRU x) (InvRU (+ x 0.5)))))
            (assert (forall ((x Real)) (=> (and (InvRU x) (>= x 2.0)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        TpaConfig tcfg;
        tcfg.use_karr_invariants = false;
        TpaResult tu = ChcTpa::solve(lra_unsafe, tcfg);
        CHECK_MSG(tu.status == LBool::UNSAT, "ChcTpa LRA unsafe failed: " + tu.reason_unknown);
        CHECK_MSG(ChcVerifier::verify_counterexample(lra_unsafe, tu.cex, verr), verr);
    }

    // 10. Clean rejections & edge cases (nonlinear, BV in TPA, no queries, 0-body query, timeout)
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem nonlin = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun P (Int) Bool)
            (assert (P 0))
            (assert (forall ((x Int) (y Int)) (=> (and (P x) (P y)) (P (+ x y)))))
            (assert (forall ((x Int)) (=> (and (P x) (< x 0)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        KindResult kr_nl = ChcKind::solve(nonlin);
        CHECK(kr_nl.status == LBool::UNKNOWN);
        CHECK(kr_nl.reason_unknown == "nonlinear-chc");
        TpaResult tr_nl = ChcTpa::solve(nonlin);
        CHECK(tr_nl.status == LBool::UNKNOWN);
        CHECK(tr_nl.reason_unknown == "nonlinear-chc");
    }
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem bv_only = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun B ((_ BitVec 8)) Bool)
            (assert (B (_ bv0 8)))
            (assert (forall ((x (_ BitVec 8))) (=> (and (B x) (= x (_ bv1 8))) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        TpaResult tr_bv = ChcTpa::solve(bv_only);
        CHECK(tr_bv.status == LBool::UNKNOWN);
        CHECK(tr_bv.reason_unknown == "bv-not-supported");
    }
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err, verr;
        ChcProblem no_query = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun PNQ (Int) Bool)
            (assert (PNQ 0))
            (assert (forall ((x Int)) (=> (PNQ x) (PNQ (+ x 1)))))
        )", ok, err);
        CHECK_MSG(ok, err);
        KindResult kr_nq = ChcKind::solve(no_query);
        CHECK(kr_nq.status == LBool::SAT);
        CHECK_MSG(ChcVerifier::verify_solution(no_query, kr_nq.solution, verr), verr);
        TpaResult tr_nq = ChcTpa::solve(no_query);
        CHECK(tr_nq.status == LBool::SAT);
        CHECK_MSG(ChcVerifier::verify_solution(no_query, tr_nq.solution, verr), verr);

        // Pre-cancelled timeout returns UNKNOWN cleanly
        TimeoutHandler cancelled;
        cancelled.request_cancel();
        KindResult kr_c = ChcKind::solve(no_query, {}, &cancelled);
        CHECK(kr_c.status == LBool::UNKNOWN);
        TpaResult tr_c = ChcTpa::solve(no_query, {}, &cancelled);
        CHECK(tr_c.status == LBool::UNKNOWN);
    }
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err, verr;
        ChcProblem nullary_q = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun PZ (Int) Bool)
            (assert (PZ 0))
            (assert (not (= 42 42)))
        )", ok, err);
        CHECK_MSG(ok, err);
        KindResult kr_z = ChcKind::solve(nullary_q);
        CHECK_MSG(kr_z.status == LBool::UNSAT, "ChcKind nullary query failed: " + kr_z.reason_unknown);
        CHECK_MSG(ChcVerifier::verify_counterexample(nullary_q, kr_z.cex, verr), verr);
        TpaResult tr_z = ChcTpa::solve(nullary_q);
        CHECK_MSG(tr_z.status == LBool::UNSAT, "ChcTpa nullary query failed: " + tr_z.reason_unknown);
        CHECK_MSG(ChcVerifier::verify_counterexample(nullary_q, tr_z.cex, verr), verr);
    }

    // 11. Regression: canonical_params variable capture in 1-relation clauses (both UNSAT & SAT)
    {
        // 11a. UNSAT: `true => inv(0)`, `inv(0) /\ (p0 = 5) => inv(1)`, `inv(1) => false`
        // where `p0` is literally `prob.rels[0].canonical_params[0]`!
        Theory th;
        th.set_logic(Logics::all_logic());
        ChcProblem prob(th);
        Sort* is = th.int_sort();
        Sort* sorts[1] = {is};
        uint32_t rid = prob.add_fresh_rel("inv", sorts);
        TermVariable* p0 = prob.rels[rid].canonical_params[0];

        HornClause c_fact;
        c_fact.constraint = th.true_term();
        c_fact.head = RelApp{rid, {th.numeral(0, is)}};
        prob.add_clause(std::move(c_fact));

        HornClause c_trans;
        c_trans.body.push_back(RelApp{rid, {th.numeral(0, is)}});
        c_trans.constraint = th.mk_eq(p0, th.numeral(5, is));
        c_trans.head = RelApp{rid, {th.numeral(1, is)}};
        prob.add_clause(std::move(c_trans));

        HornClause c_query;
        c_query.body.push_back(RelApp{rid, {th.numeral(1, is)}});
        c_query.constraint = th.true_term();
        prob.add_clause(std::move(c_query));

        for (bool verify : {false, true}) {
            std::string verr;
            KindConfig kcfg;
            kcfg.verify_solution = verify;
            KindResult kr = ChcKind::solve(prob, kcfg);
            CHECK_MSG(kr.status == LBool::UNSAT,
                      "ChcKind canonical_params capture UNSAT regression failed: " + kr.reason_unknown);
            CHECK_MSG(ChcVerifier::verify_counterexample(prob, kr.cex, verr), verr);

            TpaConfig tcfg;
            tcfg.verify_solution = verify;
            TpaResult tr = ChcTpa::solve(prob, tcfg);
            CHECK_MSG(tr.status == LBool::UNSAT,
                      "ChcTpa canonical_params capture UNSAT regression failed: " + tr.reason_unknown);
            CHECK_MSG(ChcVerifier::verify_counterexample(prob, tr.cex, verr), verr);
        }
    }
    {
        // 11b. SAT: `(p0 = 0) => inv(1)`, `inv(0) => false`
        // where `p0` is `prob.rels[0].canonical_params[0]`!
        Theory th;
        th.set_logic(Logics::all_logic());
        ChcProblem prob(th);
        Sort* is = th.int_sort();
        Sort* sorts[1] = {is};
        uint32_t rid = prob.add_fresh_rel("inv", sorts);
        TermVariable* p0 = prob.rels[rid].canonical_params[0];

        HornClause c_fact;
        c_fact.constraint = th.mk_eq(p0, th.numeral(0, is));
        c_fact.head = RelApp{rid, {th.numeral(1, is)}};
        prob.add_clause(std::move(c_fact));

        HornClause c_query;
        c_query.body.push_back(RelApp{rid, {th.numeral(0, is)}});
        c_query.constraint = th.true_term();
        prob.add_clause(std::move(c_query));

        for (bool verify : {false, true}) {
            std::string verr;
            KindConfig kcfg;
            kcfg.verify_solution = verify;
            KindResult kr = ChcKind::solve(prob, kcfg);
            CHECK_MSG(kr.status == LBool::SAT,
                      "ChcKind canonical_params capture SAT regression failed: " + kr.reason_unknown);
            CHECK_MSG(ChcVerifier::verify_solution(prob, kr.solution, verr), verr);

            TpaConfig tcfg;
            tcfg.verify_solution = verify;
            TpaResult tr = ChcTpa::solve(prob, tcfg);
            CHECK_MSG(tr.status == LBool::SAT,
                      "ChcTpa canonical_params capture SAT regression failed: " + tr.reason_unknown);
            CHECK_MSG(ChcVerifier::verify_solution(prob, tr.solution, verr), verr);
        }
    }

    // 12. Regression: 0-transition ChcTpa must never return unsound SAT when Init /\ Bad is
    //     UNKNOWN (e.g. nonlinear arithmetic) or SAT, even with verify_solution = false
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err, verr;
        // Truly UNSAT (x = 2, y = 3 satisfies x*x*x + y*y*y = 35 and x + y = 5) with 0 transitions
        ChcProblem nia_empty_tr = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun P0 (Int Int) Bool)
            (assert (forall ((x Int) (y Int))
                (=> (= (+ (* x (* x x)) (* y (* y y))) 35) (P0 x y))))
            (assert (forall ((x Int) (y Int))
                (=> (and (P0 x y) (= (+ x y) 5)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);

        TpaConfig tcfg;
        tcfg.verify_solution = false;
        tcfg.use_karr_invariants = false;
        TpaResult tr = ChcTpa::solve(nia_empty_tr, tcfg);
        CHECK_MSG(tr.status != LBool::SAT,
                  "ChcTpa returned unsound SAT on 0-transition UNSAT problem with verify_solution=false");
        if (tr.status == LBool::UNSAT) {
            CHECK_MSG(ChcVerifier::verify_counterexample(nia_empty_tr, tr.cex, verr), verr);
        }
    }
    {
        // Also verify 0-transition SAT & UNSAT linear problems directly with verify_solution=false
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err, verr;
        ChcProblem empty_tr_unsat = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun Q0 (Int) Bool)
            (assert (Q0 7))
            (assert (forall ((x Int)) (=> (and (Q0 x) (= x 7)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        TpaConfig tcfg;
        tcfg.verify_solution = false;
        tcfg.use_karr_invariants = false;
        TpaResult tu = ChcTpa::solve(empty_tr_unsat, tcfg);
        CHECK(tu.status == LBool::UNSAT);
        CHECK_MSG(ChcVerifier::verify_counterexample(empty_tr_unsat, tu.cex, verr), verr);
    }

    std::cout << "[PASS] test_tpa_and_kind_engines\n";
    ++g_passed;
}

// =========================================================================
// CHC v3 Integration Tests (All :chc.engine Modes, Multi-Theory Spacer MBP,
//                           and Adaptive Portfolio Routing)
// =========================================================================

void test_v3_integration_engines_and_portfolio() {
    // 1. OptionMap & ChcParams round-trip for all 9 :chc.engine modes and v3 feature flags
    {
        DefaultLogger logger;
        OptionMap opts(logger, false);
        CHECK(opts.has_option(":chc.engine"));
        CHECK(opts.has_option(":chc.global-guidance"));
        CHECK(opts.has_option(":chc.bit-ic3"));
        CHECK(opts.has_option(":chc.quic3"));
        CHECK(opts.has_option(":chc.tpa"));
        CHECK(opts.has_option(":chc.kind"));

        const char* valid_engines[] = {
            "auto", "portfolio", "cegar", "spacer", "symex", "kind", "tpa", "bit-ic3", "quic3"
        };
        for (const char* eng : valid_engines) {
            opts.set_from_string(":chc.engine", eng);
            CHECK(opts.chc_engine() == eng);
            ChcParams cp = ChcParams::from_option_map(opts);
            CHECK(cp.engine == eng);
        }
        opts.set_from_string(":chc.engine", "bit_ic3");
        CHECK(opts.chc_engine() == "bit-ic3");

        bool threw = false;
        try {
            opts.set_from_string(":chc.engine", "not-a-real-engine");
        } catch (const std::exception&) {
            threw = true;
        }
        CHECK(threw);

        opts.set(":chc.global-guidance", false);
        opts.set(":chc.bit-ic3", false);
        opts.set(":chc.quic3", false);
        opts.set(":chc.tpa", false);
        opts.set(":chc.kind", false);
        ChcParams cp = ChcParams::from_option_map(opts);
        CHECK(!cp.use_global_guidance);
        CHECK(!cp.enable_bit_ic3);
        CHECK(!cp.enable_quic3);
        CHECK(!cp.enable_tpa);
        CHECK(!cp.enable_kind);
    }

    auto solve_and_verify = [](const std::string& smt2,
                               const std::string& engine,
                               LBool expected,
                               const std::string& label,
                               const std::string& bv_enc = "auto") {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err, verr;
        ChcProblem prob = parse_horn_script(th, smt2, ok, err);
        CHECK_MSG(ok, label + " parse: " + err);
        ChcSolver solver(th);
        solver.params().engine = engine;
        solver.params().bv_encoding = bv_enc;
        solver.params().timeout_ms = 5000;
        ChcSolveResult r = solver.solve_problem(prob);
        CHECK_MSG(r.status == expected,
                  label + " [" + engine + "] got " + std::string(lbool_to_string(r.status)) +
                  " (" + r.reason_unknown + ")");
        if (expected == LBool::SAT) {
            CHECK_MSG(ChcVerifier::verify_solution(prob, r.solution, verr), label + ": " + verr);
        } else if (expected == LBool::UNSAT) {
            CHECK_MSG(ChcVerifier::verify_counterexample(prob, r.cex, verr), label + ": " + verr);
        }
    };

    // 2. Explicit :chc.engine kind (LIA k=2 safe, BV8 safe, LRA unsafe)
    {
        const std::string k2_lia = R"(
            (set-logic HORN)
            (declare-fun P (Int Int) Bool)
            (assert (P 0 0))
            (assert (forall ((x Int) (y Int))
                (=> (P x y) (P (+ x 1) (+ y 1)))))
            (assert (forall ((x Int) (y Int))
                (=> (and (P x y) (< x 0)) false)))
        )";
        solve_and_verify(k2_lia, "kind", LBool::SAT, "v3_kind_lia_safe");

        const std::string kind_bv = R"(
            (set-logic HORN)
            (declare-fun B ((_ BitVec 8)) Bool)
            (assert (B #x00))
            (assert (forall ((x (_ BitVec 8)))
                (=> (B x) (B (bvand (bvadd x #x02) #xfe)))))
            (assert (forall ((x (_ BitVec 8)))
                (=> (and (B x) (= (bvand x #x01) #x01)) false)))
        )";
        solve_and_verify(kind_bv, "kind", LBool::SAT, "v3_kind_bv_safe");

        const std::string kind_lra_unsat = R"(
            (set-logic HORN)
            (declare-fun R (Real) Bool)
            (assert (R 0.0))
            (assert (forall ((x Real)) (=> (R x) (R (+ x 0.5)))))
            (assert (forall ((x Real)) (=> (and (R x) (>= x 2.0)) false)))
        )";
        solve_and_verify(kind_lra_unsat, "kind", LBool::UNSAT, "v3_kind_lra_unsat");
    }

    // 3. Explicit :chc.engine tpa (two-phase LIA safe, LRA safe, multi-step LIA unsafe)
    {
        const std::string tpa_lia = R"(
            (set-logic HORN)
            (declare-fun Inv (Int Int Int) Bool)
            (assert (forall ((a Int) (b Int) (c Int))
                (=> (and (> a 0) (< b 0) (= c 1)) (Inv a b c))))
            (assert (forall ((a Int) (b Int) (c Int) (ap Int) (bp Int) (cp Int))
                (=> (and (Inv a b c)
                         (= ap (+ a 1))
                         (= bp (+ b 2))
                         (= cp (ite (>= b 0) (* 2 c) c)))
                    (Inv ap bp cp))))
            (assert (forall ((a Int) (b Int) (c Int))
                (=> (and (Inv a b c) (<= c 1) (>= b a)) false)))
        )";
        solve_and_verify(tpa_lia, "tpa", LBool::SAT, "v3_tpa_lia_two_phase");
        solve_and_verify(tpa_lia, "auto", LBool::SAT, "v3_auto_lia_two_phase");

        const std::string tpa_lia_unsat = R"(
            (set-logic HORN)
            (declare-fun U (Int) Bool)
            (assert (U 0))
            (assert (forall ((x Int)) (=> (U x) (U (+ x 1)))))
            (assert (forall ((x Int)) (=> (and (U x) (= x 12)) false)))
        )";
        solve_and_verify(tpa_lia_unsat, "tpa", LBool::UNSAT, "v3_tpa_lia_unsat");

        const std::string tpa_lra = R"(
            (set-logic HORN)
            (declare-fun S (Real Real) Bool)
            (assert (S 0.0 0.0))
            (assert (forall ((x Real) (y Real))
                (=> (S x y) (S (+ x 1.5) (+ y 0.5)))))
            (assert (forall ((x Real) (y Real))
                (=> (and (S x y) (< x y)) false)))
        )";
        solve_and_verify(tpa_lra, "tpa", LBool::SAT, "v3_tpa_lra_safe");
        solve_and_verify(tpa_lra, "auto", LBool::SAT, "v3_auto_lra_safe");
    }

    // 4. Explicit :chc.engine bit-ic3 AND auto on bitwise BV16 safe loop + unsafe overflow
    {
        const std::string bv_bitwise = R"(
            (set-logic HORN)
            (declare-fun Loop ((_ BitVec 16)) Bool)
            (assert (forall ((x (_ BitVec 16)))
                (=> (= (bvand x #x0003) #x0000) (Loop x))))
            (assert (forall ((x (_ BitVec 16)) (y (_ BitVec 16)))
                (=> (and (Loop x) (= y (bvxor (bvshl x #x0002) #x0004))) (Loop y))))
            (assert (forall ((x (_ BitVec 16)))
                (=> (and (Loop x) (distinct (bvand x #x0003) #x0000)) false)))
        )";
        solve_and_verify(bv_bitwise, "bit-ic3", LBool::SAT, "v3_bit_ic3_bitwise_safe");
        solve_and_verify(bv_bitwise, "auto", LBool::SAT, "v3_auto_bitwise_safe");

        const std::string bv_unsafe = R"(
            (set-logic HORN)
            (declare-fun Shift ((_ BitVec 8)) Bool)
            (assert (Shift #x01))
            (assert (forall ((x (_ BitVec 8))) (=> (Shift x) (Shift (bvshl x #x01)))))
            (assert (forall ((x (_ BitVec 8))) (=> (and (Shift x) (= x #x80)) false)))
        )";
        solve_and_verify(bv_unsafe, "bit-ic3", LBool::UNSAT, "v3_bit_ic3_shift_unsat");
        solve_and_verify(bv_unsafe, "auto", LBool::UNSAT, "v3_auto_shift_unsat");
    }

    // 5. Explicit :chc.engine quic3 AND auto on Eldarica splitting3 (quantified array invariant)
    {
        const std::string splitting3 = R"(
            (set-logic HORN)
            (declare-fun inv ((Array Int Int) (Array Int Int) Int) Bool)
            (assert (forall ((f (Array Int Int)) (g (Array Int Int)))
                (inv ((as const (Array Int Int)) 10)
                     ((as const (Array Int Int)) 11) 0)))
            (assert (forall ((f (Array Int Int)) (g (Array Int Int)) (x Int))
                (=> (inv f g x) (inv (store f x 1) (store g x 2) (+ x 1)))))
            (assert (forall ((f (Array Int Int)) (g (Array Int Int)) (x Int) (i Int))
                (=> (inv f g x) (> (select g i) 0))))
        )";
        solve_and_verify(splitting3, "quic3", LBool::SAT, "v3_quic3_splitting3");
        solve_and_verify(splitting3, "auto", LBool::SAT, "v3_auto_splitting3");
    }

    // 6. Multi-phase LIA (GSpacer Global Guidance via auto + spacer)
    {
        const std::string multi_phase = R"(
            (set-logic HORN)
            (declare-fun inv (Int Int) Bool)
            (assert (inv 0 5000))
            (assert (forall ((x Int) (y Int))
                (=> (and (inv x y) (< x 5000)) (inv (+ x 1) y))))
            (assert (forall ((x Int) (y Int))
                (=> (and (inv x y) (>= x 5000) (< x 10000)) (inv (+ x 1) (+ y 1)))))
            (assert (forall ((x Int) (y Int))
                (=> (and (inv x y) (= x 10000) (distinct y 10000)) false)))
        )";
        solve_and_verify(multi_phase, "spacer", LBool::SAT, "v3_spacer_gspacer_multiphase");
        solve_and_verify(multi_phase, "auto", LBool::SAT, "v3_auto_gspacer_multiphase");
    }

    // 7. Native DT MBP & BV MBP inside ChcSpacer (`project_cube_mbp`)
    {
        const std::string dt_spacer = R"(
            (set-logic HORN)
            (declare-datatypes ((Pair 0)) (((mkpair (fst Int) (snd Int)))))
            (declare-fun Inv (Pair) Bool)
            (assert (Inv (mkpair 0 0)))
            (assert (forall ((p Pair) (n Int))
                (=> (and (Inv p) (= n (+ (fst p) 1)))
                    (Inv (mkpair n (+ (snd p) 1))))))
            (assert (forall ((p Pair))
                (=> (and (Inv p) (distinct (fst p) (snd p))) false)))
        )";
        solve_and_verify(dt_spacer, "spacer", LBool::SAT, "v3_spacer_dt_mbp");
        solve_and_verify(dt_spacer, "auto", LBool::SAT, "v3_auto_dt_mbp");

        const std::string bv_native_spacer = R"(
            (set-logic HORN)
            (declare-fun BvInv ((_ BitVec 8) (_ BitVec 8)) Bool)
            (assert (BvInv #x00 #x00))
            (assert (forall ((x (_ BitVec 8)) (y (_ BitVec 8)))
                (=> (BvInv x y) (BvInv (bvadd x #x01) (bvadd y #x01)))))
            (assert (forall ((x (_ BitVec 8)) (y (_ BitVec 8)))
                (=> (and (BvInv x y) (distinct x y)) false)))
        )";
        solve_and_verify(bv_native_spacer, "spacer", LBool::SAT, "v3_spacer_bv_mbp", "native");
    }

    // 8. End-to-end SMT-LIB2 `(set-option :chc.engine ...)` routing through HelixSolver
    {
        auto run_smt2_script = [](const std::string& script) -> std::string {
            DefaultLogger logger;
            OptionMap opts(logger, true);
            HelixSolver solver(opts);
            std::ostringstream oss;
            SMTLIB2Parser parser(solver, opts, oss);
            std::istringstream iss(script);
            parser.parse_stream(iss);
            return oss.str();
        };

        std::string o1 = run_smt2_script(R"(
            (set-option :chc.engine quic3)
            (set-logic HORN)
            (declare-fun inv ((Array Int Int) Int) Bool)
            (assert (inv ((as const (Array Int Int)) 5) 0))
            (assert (forall ((a (Array Int Int)) (i Int))
                (=> (inv a i) (inv (store a i 7) (+ i 1)))))
            (assert (forall ((a (Array Int Int)) (i Int) (k Int))
                (=> (and (inv a i) (<= (select a k) 0)) false)))
            (check-sat)
        )");
        CHECK_MSG(o1.find("sat") != std::string::npos && o1.find("unsat") == std::string::npos, o1);

        std::string o2 = run_smt2_script(R"(
            (set-option :chc.engine bit-ic3)
            (set-logic HORN)
            (declare-fun P ((_ BitVec 8)) Bool)
            (assert (P #x00))
            (assert (forall ((x (_ BitVec 8))) (=> (P x) (P (bvadd x #x02)))))
            (assert (forall ((x (_ BitVec 8))) (=> (and (P x) (= (bvand x #x01) #x01)) false)))
            (check-sat)
        )");
        CHECK_MSG(o2.find("sat") != std::string::npos && o2.find("unsat") == std::string::npos, o2);
    }

    // 9. Strict cancellation check across all new explicit modes
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun P (Int) Bool)
            (assert (P 0))
            (assert (forall ((x Int)) (=> (P x) (P (+ x 1)))))
            (assert (forall ((x Int)) (=> (and (P x) (< x 0)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        for (const char* eng : {"kind", "tpa", "bit-ic3", "quic3", "auto"}) {
            TimeoutHandler cancelled;
            cancelled.request_cancel();
            ChcSolver solver(th);
            solver.params().engine = eng;
            solver.params().preprocess = false;
            ChcSolveResult r = solver.solve_problem(prob, &cancelled);
            CHECK_MSG(r.status == LBool::UNKNOWN, std::string("cancelled ") + eng);
            CHECK_MSG(r.reason_unknown == "cancelled",
                      std::string("cancelled reason ") + eng + ": " + r.reason_unknown);
        }
    }

    std::cout << "[PASS] test_v3_integration_engines_and_portfolio\n";
    ++g_passed;
}

void test_v4_integration_and_portfolio() {
    auto solve_and_verify = [](const std::string& script,
                               const std::string& engine,
                               LBool expected,
                               const std::string& label,
                               int64_t timeout_ms = 5000) {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, script, ok, err);
        CHECK_MSG(ok, label + " parse: " + err);
        ChcSolver solver(th);
        solver.params().engine = engine;
        solver.params().timeout_ms = timeout_ms;
        solver.params().verify_solution = true;
        ChcSolveResult res = solver.solve_problem(prob);
        CHECK_MSG(res.status == expected,
                  label + " (" + engine + ") expected=" + std::to_string(static_cast<int>(expected)) +
                  " got=" + std::to_string(static_cast<int>(res.status)) +
                  " reason=" + res.reason_unknown);
        std::string verr;
        if (expected == LBool::SAT) {
            CHECK_MSG(ChcVerifier::verify_solution(prob, res.solution, verr),
                      label + " verify_solution: " + verr);
        } else if (expected == LBool::UNSAT) {
            CHECK_MSG(ChcVerifier::verify_counterexample(prob, res.cex, verr),
                      label + " verify_cex: " + verr);
        }
    };

    auto run_smt2_script = [](const std::string& script) -> std::string {
        DefaultLogger logger;
        OptionMap opts(logger, true);
        HelixSolver solver(opts);
        std::ostringstream oss;
        SMTLIB2Parser parser(solver, opts, oss);
        std::istringstream iss(script);
        parser.parse_stream(iss);
        return oss.str();
    };

    // 1. 2-variable sorted array CHC via auto & portfolio (Quic3 v2)
    {
        const std::string sorted_arr = R"(
            (set-logic HORN)
            (declare-fun Inv ((Array Int Int) Int Int) Bool)
            (assert (forall ((a (Array Int Int)) (n Int))
                (=> (and (>= n 0) (= a ((as const (Array Int Int)) 0)))
                    (Inv a 0 n))))
            (assert (forall ((a (Array Int Int)) (i Int) (n Int))
                (=> (and (Inv a i n) (< i n))
                    (Inv (store a i i) (+ i 1) n))))
            (assert (forall ((a (Array Int Int)) (i Int) (n Int) (j Int) (k Int))
                (=> (and (Inv a i n) (>= i n) (<= 0 j) (< j k) (< k n)
                         (> (select a j) (select a k)))
                    false)))
        )";
        solve_and_verify(sorted_arr, "auto", LBool::SAT, "v4_2var_sorted_arr_auto");
        solve_and_verify(sorted_arr, "portfolio", LBool::SAT, "v4_2var_sorted_arr_port");
    }

    // 2. Nonlinear multi-body BV CHC (SAT & UNSAT) via auto & portfolio (ChcBitIc3 v2)
    {
        const std::string nonlin_bv_sat = R"(
            (set-logic HORN)
            (declare-fun Even ((_ BitVec 8)) Bool)
            (assert (Even #x00))
            (assert (Even #x02))
            (assert (forall ((x (_ BitVec 8)) (y (_ BitVec 8)))
                (=> (and (Even x) (Even y)) (Even (bvadd x y)))))
            (assert (forall ((x (_ BitVec 8)))
                (=> (and (Even x) (= (bvand x #x01) #x01)) false)))
        )";
        solve_and_verify(nonlin_bv_sat, "auto", LBool::SAT, "v4_nonlin_bv_sat_auto");
        solve_and_verify(nonlin_bv_sat, "portfolio", LBool::SAT, "v4_nonlin_bv_sat_port");

        const std::string nonlin_bv_unsat = R"(
            (set-logic HORN)
            (declare-fun Reach ((_ BitVec 8)) Bool)
            (assert (Reach #x01))
            (assert (Reach #x02))
            (assert (forall ((x (_ BitVec 8)) (y (_ BitVec 8)))
                (=> (and (Reach x) (Reach y)) (Reach (bvadd x y)))))
            (assert (forall ((x (_ BitVec 8)))
                (=> (and (Reach x) (= x #x05)) false)))
        )";
        solve_and_verify(nonlin_bv_unsat, "auto", LBool::UNSAT, "v4_nonlin_bv_unsat_auto");
        solve_and_verify(nonlin_bv_unsat, "portfolio", LBool::UNSAT, "v4_nonlin_bv_unsat_port");
    }

    // 3. Split-TPA / LRA-Lin deep multi-step transition system via tpa & auto
    {
        const std::string lra_tpa = R"(
            (set-logic HORN)
            (declare-fun Inv (Real Real) Bool)
            (assert (Inv 0.0 0.0))
            (assert (forall ((x Real) (y Real))
                (=> (and (Inv x y) (< x 200.0))
                    (Inv (+ x 0.5) (+ y 1.0)))))
            (assert (forall ((x Real) (y Real))
                (=> (and (Inv x y) (>= x 200.0) (< y 400.0))
                    false)))
        )";
        solve_and_verify(lra_tpa, "tpa", LBool::SAT, "v4_lra_lin_tpa");
        solve_and_verify(lra_tpa, "auto", LBool::SAT, "v4_lra_lin_auto");
    }

    // 4. 3D multi-phase GSpacer CHC (ite phase transition) via spacer & portfolio
    {
        const std::string gspacer_3d = R"(
            (set-logic HORN)
            (declare-fun Inv (Int Int Int) Bool)
            (assert (Inv 0 200 400))
            (assert (forall ((a Int) (b Int) (c Int))
                (=> (Inv a b c)
                    (Inv (+ a 1)
                         (ite (<= 200 a) b (+ b 1))
                         (ite (<= 200 a) (+ c 2) c)))))
            (assert (forall ((a Int) (b Int) (c Int))
                (=> (and (Inv a b c) (>= b 400) (not (= c (* 2 a))))
                    false)))
        )";
        solve_and_verify(gspacer_3d, "spacer", LBool::SAT, "v4_gspacer_3d_spacer");
        solve_and_verify(gspacer_3d, "portfolio", LBool::SAT, "v4_gspacer_3d_port");
    }

    // 5. define-fun-rec + native declare-rel/declare-var/rule/query through portfolio
    {
        std::string o_rec = run_smt2_script(R"(
            (set-option :chc.engine portfolio)
            (set-logic HORN)
            (define-fun-rec sum_up ((n Int)) Int
                (ite (<= n 0) 0 (+ n (sum_up (- n 1)))))
            (declare-fun Inv (Int) Bool)
            (assert (forall ((n Int)) (=> (>= n 0) (Inv n))))
            (assert (forall ((n Int)) (=> (and (Inv n) (< (sum_up n) 0)) false)))
            (check-sat)
        )");
        CHECK_MSG(o_rec.find("sat") != std::string::npos && o_rec.find("unsat") == std::string::npos,
                  "v4_define_fun_rec: " + o_rec);

        std::string o_fp = run_smt2_script(R"(
            (set-option :chc.engine portfolio)
            (declare-rel P (Int Int))
            (declare-var x Int)
            (declare-var y Int)
            (rule (P 0 0))
            (rule (=> (P x y) (P (+ x 1) (+ y 1))))
            (query (and (P x y) (distinct x y)))
            (query (and (P x y) (= x 3) (= y 3)))
        )");
        auto p1 = o_fp.find("unsat");
        auto p2 = o_fp.find("sat", p1 == std::string::npos ? 0 : p1 + 5);
        CHECK_MSG(p1 != std::string::npos && p2 != std::string::npos,
                  "v4_native_fp_syntax: " + o_fp);
    }

    // 6. Tight timeout adherence in template interpolation with mod (no box-opt overrun)
    {
        const std::string mod_split = R"(
            (set-logic HORN)
            (declare-fun Inv (Int Int Int Int) Bool)
            (assert (Inv 0 0 0 500))
            (assert (forall ((a Int) (b Int) (c Int) (d Int) (e Int) (f Int) (g Int) (h Int))
                (=> (and (Inv c a b d)
                         (= f (+ 1 a))
                         (= g (ite (<= 500 c) (+ (- 1) b) (+ 1 b)))
                         (= h (ite (>= c 500) (+ 1 d) (+ (- 1) d)))
                         (= e (mod (+ 1 c) 1000)))
                    (Inv e f g h))))
            (assert (forall ((a Int) (b Int) (c Int) (d Int))
                (=> (and (Inv a b c d) (not (= c d)) (= b 2250)) false)))
        )";
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, mod_split, ok, err);
        CHECK_MSG(ok, err);
        ChcSolver solver(th);
        solver.params().engine = "cegar";
        solver.params().timeout_ms = 250;
        auto t0 = std::chrono::steady_clock::now();
        ChcSolveResult res = solver.solve_problem(prob);
        auto elapsed_ms = std::chrono::duration_cast<std::chrono::milliseconds>(
            std::chrono::steady_clock::now() - t0).count();
        CHECK_MSG(res.status != LBool::UNSAT, "mod_split must not report spurious UNSAT");
        CHECK_MSG(elapsed_ms < 1500, "template-interp box timeout overran: " + std::to_string(elapsed_ms) + "ms");
    }

    // 7. Regression guard: internal @diff witness must be detected as a leaked aux symbol
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        Sort* arr_s = th.get_array_sort(th.int_sort(), th.int_sort());
        Term* a = th.term(th.declare_fun("a", {}, arr_s));
        Term* b = th.term(th.declare_fun("b", {}, arr_s));
        Sort* ps[2] = {arr_s, arr_s};
        FunctionSymbol* diff_fn = th.get_function(smtlib::DIFF, ps);
        Term* dt = th.term(diff_fn, a, b);
        CHECK_MSG(term_has_leaked_aux_symbol(dt), "@diff must be flagged by term_has_leaked_aux_symbol");
    }

    std::cout << "[PASS] test_v4_integration_and_portfolio\n";
    ++g_passed;
}

void test_v45_portfolio_observability_and_escalation() {
    // 1. Extracted chc_convex_closure.hpp standalone & ray-cone helper check
    {
        std::vector<std::vector<Rational>> tetra = {
            {Rational::value_of(0), Rational::value_of(0), Rational::value_of(0)},
            {Rational::value_of(2), Rational::value_of(0), Rational::value_of(0)},
            {Rational::value_of(0), Rational::value_of(2), Rational::value_of(0)},
            {Rational::value_of(0), Rational::value_of(0), Rational::value_of(2)},
        };
        ConvexClosureResult cc = ConvexClosure::compute(tetra);
        CHECK_MSG(cc.valid && cc.affine_dim == 3 && cc.param_hull_ineqs.size() == 4,
                  "3D simplex ConvexClosure via chc_convex_closure.hpp");
        auto cone = ConvexClosure::filter_ray_cone(
            cc.param_hull_ineqs,
            {Rational::value_of(1), Rational::value_of(1), Rational::value_of(1)});
        CHECK_MSG(cone.size() == 3, "3D simplex ray cone keeps the 3 non-negativity facets");
    }

    // 2. OptionMap & ChcParams round-trip for :chc.portfolio-max-rounds
    {
        DefaultLogger logger;
        OptionMap opts(logger, false);
        CHECK(opts.has_option(":chc.portfolio-max-rounds"));
        CHECK(opts.chc_portfolio_max_rounds() == 6);
        ChcParams def_p = ChcParams::from_option_map(opts);
        CHECK(def_p.portfolio_max_rounds == 6u);
        CHECK(def_p.logger == &logger);

        opts.set_from_string(":chc.portfolio-max-rounds", "0");
        CHECK(opts.chc_portfolio_max_rounds() == 0);
        CHECK(ChcParams::from_option_map(opts).portfolio_max_rounds == 0u);

        opts.set(":chc.portfolio-max-rounds", int64_t{4});
        CHECK(std::get<int64_t>(opts.get(":chc.portfolio-max-rounds")) == 4);
        CHECK(ChcParams::from_option_map(opts).portfolio_max_rounds == 4u);

        bool threw = false;
        try {
            opts.set(":chc.portfolio-max-rounds", int64_t{-1});
        } catch (const std::exception&) {
            threw = true;
        }
        CHECK(threw);
    }

    // 3. Geometric escalation budget helper: unbounded, bounded, final-round, overflow safety
    {
        // Unbounded: r=2..6 -> 2s, 6s, 18s, 54s, 162s
        const int64_t expected_ms[] = {2000, 6000, 18000, 54000, 162000};
        ChcRoundBudget prev;
        for (uint32_t r = 2; r <= 6; ++r) {
            ChcRoundBudget rb = compute_escalation_round_budget(r, 6u, -1, 4u);
            CHECK_MSG(rb.round == r, "round index");
            CHECK_MSG(rb.base_slice_ms == expected_ms[r - 2],
                      "unbounded geo slice r=" + std::to_string(r) + " got " + std::to_string(rb.base_slice_ms));
            CHECK_MSG(rb.symex_slice_ms > 0 && rb.symex_slice_ms <= rb.base_slice_ms,
                      "symex slice bounded by base slice");
            if (r > 2) {
                CHECK(rb.spacer_max_pobs > prev.spacer_max_pobs);
                CHECK(rb.spacer_max_level > prev.spacer_max_level);
                CHECK(rb.kind_max_k > prev.kind_max_k);
                CHECK(rb.tpa_max_level > prev.tpa_max_level);
                CHECK(rb.tpa_max_refinements > prev.tpa_max_refinements);
                CHECK(rb.cegar_max_iterations > prev.cegar_max_iterations);
                CHECK(rb.bit_ic3_max_pobs > prev.bit_ic3_max_pobs);
                CHECK(rb.quic3_max_pobs > prev.quic3_max_pobs);
                CHECK(rb.symex_max_depth > prev.symex_max_depth);
                CHECK(rb.symex_max_states > prev.symex_max_states);
            }
            prev = rb;
        }

        // Bounded fair sharing & clamping
        ChcRoundBudget b2 = compute_escalation_round_budget(2u, 6u, 20000, 4u);
        CHECK(b2.base_slice_ms == 2000); // min(2000, 20000/4)
        ChcRoundBudget b3 = compute_escalation_round_budget(3u, 6u, 20000, 4u);
        CHECK(b3.base_slice_ms == 5000); // min(6000, 20000/4)
        ChcRoundBudget b_final = compute_escalation_round_budget(6u, 6u, 15000, 1u);
        CHECK(b_final.base_slice_ms == 15000); // final round, last engine gets full remainder
        ChcRoundBudget b_zero = compute_escalation_round_budget(3u, 6u, 0, 2u);
        CHECK(b_zero.base_slice_ms == 0 && b_zero.symex_slice_ms == 0);

        // High round number must never overflow
        ChcRoundBudget b_high = compute_escalation_round_budget(20u, 20u, -1, 2u);
        CHECK(b_high.base_slice_ms == 600000);
    }

    // 4. winning_engine + stage_trace + strict single-engine modes
    {
        const std::string lia_safe = R"(
            (set-logic HORN)
            (declare-fun P (Int) Bool)
            (assert (P 0))
            (assert (forall ((x Int)) (=> (and (P x) (< x 50)) (P (+ x 1)))))
            (assert (forall ((x Int)) (=> (and (P x) (< x 0)) false)))
        )";
        for (const char* eng : {"cegar", "spacer", "kind", "tpa"}) {
            Theory th;
            th.set_logic(Logics::all_logic());
            bool ok = false;
            std::string err;
            ChcProblem prob = parse_horn_script(th, lia_safe, ok, err);
            CHECK_MSG(ok, err);
            ChcSolver solver(th);
            solver.params().engine = eng;
            solver.params().preprocess = false;
            solver.params().timeout_ms = 5000;
            ChcSolveResult r = solver.solve_problem(prob);
            CHECK_MSG(r.status == LBool::SAT, std::string("single-engine ") + eng);
            CHECK_MSG(r.stats.winning_engine == eng,
                      std::string("winning_engine expected ") + eng + " got " + r.stats.winning_engine);
            CHECK_MSG(solver.last_stats().winning_engine == eng, "last_stats() winning_engine");
            CHECK_MSG(r.stats.stage_trace.size() == 1u &&
                          r.stats.stage_trace[0].engine == eng &&
                          r.stats.stage_trace[0].round == 1u &&
                          r.stats.stage_trace[0].outcome == "sat",
                      std::string("strict single-engine stage_trace for ") + eng);
            CHECK(r.stats.portfolio_stages == 1u && r.stats.portfolio_rounds == 1u);
        }

        // Explicit bit-ic3 on pure LIA must record inapplicable and NEVER switch engines
        {
            Theory th;
            th.set_logic(Logics::all_logic());
            bool ok = false;
            std::string err;
            ChcProblem prob = parse_horn_script(th, lia_safe, ok, err);
            CHECK_MSG(ok, err);
            ChcSolver solver(th);
            solver.params().engine = "bit-ic3";
            solver.params().preprocess = false;
            ChcSolveResult r = solver.solve_problem(prob);
            CHECK(r.status == LBool::UNKNOWN);
            CHECK(r.stats.winning_engine.empty());
            CHECK(!r.stats.stage_trace.empty());
            for (const auto& st : r.stats.stage_trace) {
                CHECK_MSG(st.engine == "bit-ic3" && st.outcome == "inapplicable",
                          "inapplicable bit-ic3 trace");
            }
        }

        // Explicit cegar on BV must stay strictly single-engine (never silently run symex!)
        {
            const std::string bv_hard = R"(
                (set-logic HORN)
                (declare-fun B ((_ BitVec 8)) Bool)
                (assert (B #x00))
                (assert (forall ((x (_ BitVec 8))) (=> (B x) (B (bvadd x #x01)))))
                (assert (forall ((x (_ BitVec 8))) (=> (and (B x) (= x #x03)) false)))
            )";
            Theory th;
            th.set_logic(Logics::all_logic());
            bool ok = false;
            std::string err;
            ChcProblem prob = parse_horn_script(th, bv_hard, ok, err);
            CHECK_MSG(ok, err);
            ChcSolver solver(th);
            solver.params().engine = "cegar";
            solver.params().preprocess = false;
            solver.params().max_iterations = 1; // Force cegar to stop early without solving
            ChcSolveResult r = solver.solve_problem(prob);
            for (const auto& st : r.stats.stage_trace) {
                CHECK_MSG(st.engine != "symex" && st.engine != "bit-ic3" && st.engine != "kind",
                          "explicit cegar on BV must never switch to " + st.engine);
            }
        }

        // Trivial preprocess SAT sets winning_engine = "preprocess"
        {
            const std::string trivial_sat = R"(
                (set-logic HORN)
                (declare-fun P (Int) Bool)
                (assert (P 0))
            )";
            Theory th;
            th.set_logic(Logics::all_logic());
            bool ok = false;
            std::string err;
            ChcProblem prob = parse_horn_script(th, trivial_sat, ok, err);
            CHECK_MSG(ok, err);
            ChcSolver solver(th);
            ChcSolveResult r = solver.solve_problem(prob);
            CHECK(r.status == LBool::SAT);
            CHECK_MSG(r.stats.winning_engine == "preprocess", "trivial winning_engine");
            CHECK(!r.stats.stage_trace.empty() && r.stats.stage_trace[0].engine == "preprocess");
        }
    }

    // 5. Portfolio observability, verbose LogProxy output, and :chc.portfolio-max-rounds = 0
    {
        struct CaptureLogger final : public LogProxy {
            std::vector<std::string> lines;
            CaptureLogger() { level_ = LOGLEVEL_DEBUG; }
            void log(int /*lvl*/, const std::string& msg) override { lines.push_back(msg); }
        };
        const std::string lia_port = R"(
            (set-logic HORN)
            (declare-fun Inv (Int Int) Bool)
            (assert (Inv 0 0))
            (assert (forall ((x Int) (y Int))
                (=> (and (Inv x y) (< x 100)) (Inv (+ x 1) (+ y 1)))))
            (assert (forall ((x Int) (y Int))
                (=> (and (Inv x y) (distinct x y)) false)))
        )";
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, lia_port, ok, err);
        CHECK_MSG(ok, err);

        CaptureLogger cap;
        ChcSolver solver(th);
        solver.params().engine = "portfolio";
        solver.params().portfolio_max_rounds = 0; // Single round only
        solver.params().logger = &cap;
        solver.params().timeout_ms = 5000;
        ChcSolveResult r = solver.solve_problem(prob);
        CHECK(r.status == LBool::SAT);
        CHECK_MSG(!r.stats.winning_engine.empty(), "portfolio winning_engine populated");
        CHECK_MSG(!r.stats.stage_trace.empty(), "portfolio stage_trace populated");
        for (const auto& st : r.stats.stage_trace) {
            CHECK_MSG(st.round <= 1u, "portfolio_max_rounds=0 must stay in round <= 1");
        }
        bool logged_trace = false;
        for (const auto& line : cap.lines) {
            if (line.find("winning_engine=" + r.stats.winning_engine) != std::string::npos &&
                line.find("trace=[") != std::string::npos) {
                logged_trace = true;
                break;
            }
        }
        CHECK_MSG(logged_trace, "verbose logger must emit winning_engine and stage trace");
    }

    // 6. portfolio_max_rounds = 0 vs >= 2 on a hard unsolved problem with tight timeout
    {
        const std::string hard_div = R"(
            (set-logic HORN)
            (declare-fun P (Int Int Int) Bool)
            (assert (forall ((x Int) (y Int) (z Int))
                (=> (and (= x 1) (= y 1) (= z 0)) (P x y z))))
            (assert (forall ((x Int) (y Int) (z Int))
                (=> (P x y z) (P (+ (* x 3) y) (+ x (* y 2)) (+ z 1)))))
            (assert (forall ((x Int) (y Int) (z Int))
                (=> (and (P x y z) (< (+ (* x x) (* y y)) (- 1))) false)))
        )";
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, hard_div, ok, err);
        CHECK_MSG(ok, err);

        ChcSolver s_single(th);
        s_single.params().engine = "auto";
        s_single.params().portfolio_max_rounds = 0;
        s_single.params().timeout_ms = 1200;
        ChcSolveResult r0 = s_single.solve_problem(prob);
        for (const auto& st : r0.stats.stage_trace) {
            CHECK_MSG(st.round <= 1u, "max_rounds=0 must never enter round >= 2");
        }

        ChcSolver s_esc(th);
        s_esc.params().engine = "auto";
        s_esc.params().portfolio_max_rounds = 3;
        s_esc.params().timeout_ms = 1500;
        ChcSolveResult r3 = s_esc.solve_problem(prob);
        CHECK_MSG(!r3.stats.stage_trace.empty(), "escalated trace non-empty");
        if (r3.status == LBool::UNKNOWN) {
            CHECK(r3.stats.winning_engine.empty());
        } else {
            CHECK(!r3.stats.winning_engine.empty());
        }
    }

    std::cout << "[PASS] test_v45_portfolio_observability_and_escalation\n";
    ++g_passed;
}

void test_bv_signed_and_horn_mode() {
    // 1. SMTLIB2Parser -horn mode: empty script and header-only `(set-logic HORN)` implicitly return `sat`
    {
        DefaultLogger logger;
        OptionMap opts(logger, true);
        HelixSolver solver(opts);
        std::ostringstream oss;
        SMTLIB2Parser parser(solver, opts, oss);
        parser.set_horn_mode(true);
        CHECK(parser.parse_string("", "<empty>") == 0);
        CHECK_MSG(oss.str() == "sat\n", "Expected implicit sat on empty -horn script, got: " + oss.str());
    }
    {
        DefaultLogger logger;
        OptionMap opts(logger, true);
        HelixSolver solver(opts);
        std::ostringstream oss;
        SMTLIB2Parser parser(solver, opts, oss);
        parser.set_horn_mode(true);
        CHECK(parser.parse_string("(set-logic HORN)\n", "<header-only>") == 0);
        CHECK_MSG(oss.str() == "sat\n", "Expected implicit sat on header-only -horn script, got: " + oss.str());
    }
    // Standard SMT2 mode (horn_mode=false) stays silent when no check-sat is present
    {
        DefaultLogger logger;
        OptionMap opts(logger, true);
        HelixSolver solver(opts);
        std::ostringstream oss;
        SMTLIB2Parser parser(solver, opts, oss);
        CHECK(parser.parse_string("(set-logic HORN)\n", "<smt2-silent>") == 0);
        CHECK_MSG(oss.str().empty(), "Standard SMT2 must stay silent without check-sat, got: " + oss.str());
    }

    // 2. Signed word-level BV-to-LIA fast path: 32-bit signed relational invariant (bvsle + bvadd + const bvmul)
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun Inv ((_ BitVec 32) (_ BitVec 32)) Bool)
            (assert (forall ((x (_ BitVec 32)) (y (_ BitVec 32)))
                (=> (and (bvsle #x00000000 x) (bvsle x #x00000064) (= y (bvadd x #x00000002)))
                    (Inv x y))))
            (assert (forall ((x (_ BitVec 32)) (y (_ BitVec 32)))
                (=> (and (Inv x y) (bvsle x #x00000064))
                    (Inv (bvadd x #x00000001) (bvadd y #x00000001)))))
            (assert (forall ((x (_ BitVec 32)) (y (_ BitVec 32)))
                (=> (and (Inv x y) (bvsle (bvadd y (bvmul #xffffffff x)) #x00000001))
                    false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        BvSignedProfile spf = ChcBvSigned::analyze_profile(prob);
        CHECK(spf.signed_dominant);
        CHECK(spf.no_overflow_eligible);

        ChcSolver solver(th);
        solver.params().engine = "auto";
        solver.params().timeout_ms = 5000;
        ChcSolveResult r = solver.solve_problem(prob);
        CHECK(r.status == LBool::SAT);
        std::string verr;
        CHECK_MSG(ChcVerifier::verify_solution(prob, r.solution, verr), verr);
        std::string mdl = solver.format_last_model();
        CHECK_MSG(mdl.find("ubv_to_int") == std::string::npos, mdl);
    }

    // 3. Signed wrap-around soundness: 8-bit signed overflow makes x reach negative (-128)!
    //    NoOverflow would think x >= 120 is inductive (SAT), so mandatory BV verification MUST reject
    //    NoOverflow and ExactModulo MUST soundly return UNSAT with a valid exact-BV counterexample!
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun P ((_ BitVec 8)) Bool)
            (assert (P #x7e))
            (assert (forall ((x (_ BitVec 8))) (=> (P x) (P (bvadd x #x01)))))
            (assert (forall ((x (_ BitVec 8))) (=> (and (P x) (bvslt x #x00)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        ChcSolver solver(th);
        solver.params().engine = "spacer";
        solver.params().timeout_ms = 5000;
        ChcSolveResult r = solver.solve_problem(prob);
        CHECK_MSG(r.status == LBool::UNSAT, "Wrap-around overflow must be UNSAT, never unsound SAT!");
        std::string verr;
        CHECK_MSG(ChcVerifier::verify_counterexample(prob, r.cex, verr), verr);
    }

    // 4. Phase 2 extended ops in signed domain: sign_extend, zero_extend, extract, bvult, bvashr, bvnot
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun S ((_ BitVec 16) (_ BitVec 16)) Bool)
            (assert (forall ((a (_ BitVec 8)))
                (=> (bvsle #x00 a)
                    (S ((_ sign_extend 8) a) ((_ zero_extend 8) a)))))
            (assert (forall ((x (_ BitVec 16)) (y (_ BitVec 16)))
                (=> (and (S x y) (bvult x #x0010))
                    (S (bvashr x #x0001) (bvashr y #x0001)))))
            (assert (forall ((x (_ BitVec 16)) (y (_ BitVec 16)))
                (=> (and (S x y) (not (= ((_ extract 7 0) x) ((_ extract 7 0) y))))
                    false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        BvSignedProfile spf = ChcBvSigned::analyze_profile(prob);
        CHECK(spf.signed_dominant);
        CHECK(!spf.no_overflow_eligible);

        ChcSolver solver(th);
        solver.params().engine = "spacer";
        solver.params().timeout_ms = 5000;
        ChcSolveResult r = solver.solve_problem(prob);
        CHECK(r.status == LBool::SAT);
        std::string verr;
        CHECK_MSG(ChcVerifier::verify_solution(prob, r.solution, verr), verr);
    }

    std::cout << "[PASS] test_bv_signed_and_horn_mode\n";
    ++g_passed;
}

void test_spacer_farkas_iuc_persistent_pob_and_ctp() {
    // 1. Direct unit check: equality splitting, re-merging, problem constant extraction,
    //    and Farkas linear combination + inductive bound weakening (`generalize_farkas_and_weaken`).
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun Inv (Int Int) Bool)
            (assert (forall ((x Int) (y Int)) (=> (and (<= x y) (>= x 8512)) (Inv x y))))
            (assert (forall ((x Int) (y Int)) (=> (Inv x y) (Inv (+ x 1) (+ y 1)))))
            (assert (forall ((x Int) (y Int)) (=> (and (Inv x y) (> x y)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);

        // Problem constant extraction picks up 8512 and 1 cleanly
        std::vector<BigInt> pconsts = collect_problem_int_constants(prob);
        CHECK(std::binary_search(pconsts.begin(), pconsts.end(), BigInt(8512)));
        CHECK(std::binary_search(pconsts.begin(), pconsts.end(), BigInt(1)));

        // Equality splitting -> half-spaces -> re-merge roundtrip
        TermVariable* x = prob.rels[0].canonical_params[0];
        TermVariable* y = prob.rels[0].canonical_params[1];
        Term* eq_x = th.mk_eq(x, th.numeral(10, th.int_sort()));
        std::vector<Term*> split = split_arith_equalities_for_mic(th, {eq_x});
        CHECK_MSG(split.size() == 2, "expected equality to split into 2 half-spaces");
        remerge_arith_equalities_after_mic(th, split);
        CHECK_MSG(split.size() == 1, "expected opposite half-spaces to re-merge into 1 equality");

        // Farkas combination: point bounds `x >= 5 /\ y <= 4` blocked at body_lvl=1 (checking both
        // fact and transition clauses with self-inductiveness) collapse into `y - x <= -1` at INF_LEVEL!
        ChcPropSolver prop(prob);
        Sort* i2[2] = {th.int_sort(), th.int_sort()};
        Term* lit_x = th.term(th.get_function(smtlib::GEQ, i2), x, th.numeral(5, th.int_sort()));
        Term* lit_y = th.term(th.get_function(smtlib::LEQ, i2), y, th.numeral(4, th.int_sort()));
        FarkasIucOutcome iuc = generalize_farkas_and_weaken(
            th, prop, prob, 0, 1, {lit_x, lit_y}, 2, nullptr, &pconsts, /*enable_farkas=*/true);
        CHECK_MSG(iuc.improved && iuc.farkas_hits >= 1u && iuc.lits.size() == 1u,
                  "expected Farkas combination to compress 2 point bounds into 1 difference literal");
        CHECK_MSG(iuc.block_level == ChcPropSolver::INF_LEVEL,
                  "expected combined difference literal `y - x <= -1` to be self-inductive at INF_LEVEL");
    }

    // 2. Nonlinear 2-body difference-invariant CHC solved by Spacer (Farkas + Persistent POB)
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun Step (Int Int Int) Bool)
            (declare-fun Comb (Int Int Int) Bool)
            (assert (forall ((a Int) (b Int) (c Int))
                (=> (and (<= a b) (<= b c)) (Step a b c))))
            (assert (forall ((a Int) (b Int) (c Int) (d Int))
                (=> (and (Step a b c) (<= c d)) (Step a b d))))
            (assert (forall ((a Int) (b Int) (c Int) (d Int) (e Int))
                (=> (and (Step a b c) (Step c d e)) (Comb a b e))))
            (assert (forall ((a Int) (b Int) (c Int))
                (=> (and (Comb a b c) (> a c)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        ChcSolver solver(th);
        solver.params().engine = "spacer";
        solver.params().timeout_ms = 5000;
        ChcSolveResult r = solver.solve_problem(prob);
        CHECK_MSG(r.status == LBool::SAT, "nonlinear diff CHC expected SAT: " + r.reason_unknown);
        std::string verr;
        CHECK_MSG(ChcVerifier::verify_solution(prob, r.solution, verr), verr);
    }

    // 3. Multi-location CFG (5 locations + state-machine thresholds) exercising recursive CTP & persistent POB
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun L0 (Int Int) Bool)
            (declare-fun L1 (Int Int) Bool)
            (declare-fun L2 (Int Int) Bool)
            (declare-fun L3 (Int Int) Bool)
            (declare-fun L4 (Int Int) Bool)
            (assert (L0 8512 0))
            (assert (forall ((s Int) (k Int)) (=> (and (L0 s k) (<= s 8512)) (L1 8560 (+ k 1)))))
            (assert (forall ((s Int) (k Int)) (=> (and (L1 s k) (<= s 8560)) (L2 8576 (+ k 1)))))
            (assert (forall ((s Int) (k Int)) (=> (and (L2 s k) (<= s 8576)) (L3 8641 (+ k 1)))))
            (assert (forall ((s Int) (k Int)) (=> (and (L3 s k) (<= s 8641)) (L4 8656 (+ k 1)))))
            (assert (forall ((s Int) (k Int)) (=> (and (L4 s k) (< k 10)) (L0 8512 k))))
            (assert (forall ((s Int) (k Int)) (=> (and (L4 s k) (< s 8656)) false)))
            (assert (forall ((s Int) (k Int)) (=> (and (L3 s k) (< k 3)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        ChcSolver solver(th);
        solver.params().engine = "spacer";
        solver.params().preprocess = false;
        solver.params().timeout_ms = 5000;
        ChcSolveResult r = solver.solve_problem(prob);
        CHECK_MSG(r.status == LBool::SAT, "5-loc CFG SAT failed: " + r.reason_unknown);
        std::string verr;
        CHECK_MSG(ChcVerifier::verify_solution(prob, r.solution, verr), verr);
    }

    // 4. Multi-location UNSAT soundness check under persistent POB + multi-step CTP
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun S0 (Int Int) Bool)
            (declare-fun S1 (Int Int) Bool)
            (declare-fun S2 (Int Int) Bool)
            (declare-fun S3 (Int Int) Bool)
            (assert (S0 0 0))
            (assert (forall ((x Int) (y Int)) (=> (S0 x y) (S1 (+ x 1) (+ y 2)))))
            (assert (forall ((x Int) (y Int)) (=> (S1 x y) (S2 (+ x 1) (+ y 2)))))
            (assert (forall ((x Int) (y Int)) (=> (S2 x y) (S3 (+ x 1) (+ y 2)))))
            (assert (forall ((x Int) (y Int)) (=> (S3 x y) (S0 x y))))
            (assert (forall ((x Int) (y Int)) (=> (and (S3 x y) (= x 6) (= y 12)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        ChcSolver solver(th);
        solver.params().engine = "spacer";
        solver.params().preprocess = false;
        solver.params().timeout_ms = 5000;
        ChcSolveResult r = solver.solve_problem(prob);
        CHECK_MSG(r.status == LBool::UNSAT, "4-loc CFG UNSAT failed: " + r.reason_unknown);
        std::string verr;
        CHECK_MSG(ChcVerifier::verify_counterexample(prob, r.cex, verr), verr);
    }

    // 5. Zero-overhead native Simplex Farkas extraction (`extract_farkas=true`) & CEGAR diamond backward-subsumption soundness
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun Inv (Int Int) Bool)
            (assert (forall ((x Int) (y Int)) (=> (and (<= x y) (<= x 8640)) (Inv x y))))
            (assert (forall ((x Int) (y Int)) (=> (and (Inv x y) (< x 8640)) (Inv (+ x 1) (+ y 1)))))
            (assert (forall ((x Int) (y Int)) (=> (and (Inv x y) (> x y)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        ChcPropSolver prop(prob);
        TermVariable* x = prob.rels[0].canonical_params[0];
        TermVariable* y = prob.rels[0].canonical_params[1];
        Sort* i2[2] = {th.int_sort(), th.int_sort()};
        Term* lx = th.term(th.get_function(smtlib::GEQ, i2), x, th.numeral(10, th.int_sort()));
        Term* ly = th.term(th.get_function(smtlib::LEQ, i2), y, th.numeral(9, th.int_sort()));
        std::array<Term*, 2> cl{lx, ly};
        PropCheckResult pr = prop.check_rel_transition(0, 0, cl, false, /*extract_farkas=*/true);
        CHECK_MSG(pr.status == LBool::UNSAT, "expected UNSAT on base clause");
        CHECK_MSG(!pr.farkas_lits.empty(), "expected zero-overhead Simplex Farkas extraction to return exact half-spaces");

        // Diamond CFG verifying CEGAR backward subsumption never drops sibling incoming edges
        ChcProblem dprob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun S0 (Int) Bool)
            (declare-fun S1 (Int) Bool)
            (declare-fun S2 (Int) Bool)
            (declare-fun S3 (Int) Bool)
            (assert (S0 0))
            (assert (forall ((x Int)) (=> (and (S0 x) (< x 5)) (S0 (+ x 1)))))
            (assert (forall ((x Int)) (=> (S0 x) (S1 x))))
            (assert (forall ((x Int)) (=> (and (S0 x) (>= x 2)) (S2 x))))
            (assert (forall ((x Int)) (=> (S1 x) (S3 x))))
            (assert (forall ((x Int)) (=> (S2 x) (S3 x))))
            (assert (forall ((x Int)) (=> (and (S3 x) (< x 0)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        ChcSolver csolver(th);
        csolver.params().engine = "cegar";
        csolver.params().template_interp = false;
        csolver.params().timeout_ms = 5000;
        ChcSolveResult cr = csolver.solve_problem(dprob);
        CHECK_MSG(cr.status == LBool::SAT, "CEGAR diamond CFG expected SAT: " + cr.reason_unknown);
        std::string verr;
        CHECK_MSG(ChcVerifier::verify_solution(dprob, cr.solution, verr), verr);
    }

    // 6. Sound DAG-memoized nonlinear counterexample verification (fib(16): >10000 tree nodes, <40 DAG nodes)
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem fib_prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun Fib (Int Int) Bool)
            (assert (Fib 0 0))
            (assert (Fib 1 1))
            (assert (forall ((n Int) (r1 Int) (r2 Int))
                (=> (and (>= n 2) (Fib (- n 1) r1) (Fib (- n 2) r2))
                    (Fib n (+ r1 r2)))))
            (assert (forall ((r Int)) (=> (and (Fib 16 r) (= r 987)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        ChcSolver solver(th);
        solver.params().engine = "spacer";
        solver.params().preprocess = false;
        solver.params().timeout_ms = 5000;
        ChcSolveResult fr = solver.solve_problem(fib_prob);
        CHECK_MSG(fr.status == LBool::UNSAT, "Fib(16) expected UNSAT: " + fr.reason_unknown);
        std::string verr;
        CHECK_MSG(ChcVerifier::verify_counterexample(fib_prob, fr.cex, verr, nullptr, "auto", &fr.cex), verr);
        CHECK_MSG(fr.cex.nodes.size() <= 64u, "Expected compact DAG counterexample for Fib(16)");
    }

    std::cout << "[PASS] test_spacer_farkas_iuc_persistent_pob_and_ctp\n";
    ++g_passed;
}

void test_spacer_expand_bnd_concretize_and_mbi() {
    // 1. Multi-theory Model-Based Interpolation (MBI): LIA (forward & reverse CNF), Array+LIA, and DT+LIA
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        Sort* i_s = th.int_sort();
        Sort* i2[2] = {i_s, i_s};
        TermVariable* x = th.create_term_variable("x", i_s);
        TermVariable* y = th.create_term_variable("y", i_s);
        TermVariable* a_loc = th.create_term_variable("a_loc", i_s);
        TermVariable* b_loc = th.create_term_variable("b_loc", i_s);

        // A: a_loc >= 0 /\ x = a_loc + 5 /\ y = a_loc + 2  (implies x - y = 3 /\ x >= 5)
        // B: b_loc >= 0 /\ x + b_loc <= 4                  (implies x <= 4)
        std::array<Term*, 3> fa_arr3{
            th.term(th.get_function(smtlib::GEQ, i2), a_loc, th.numeral(0, i_s)),
            th.mk_eq(x, th.term(th.get_function(smtlib::PLUS, i2), a_loc, th.numeral(5, i_s))),
            th.mk_eq(y, th.term(th.get_function(smtlib::PLUS, i2), a_loc, th.numeral(2, i_s))),
        };
        Term* fa = th.mk_and(fa_arr3);
        Term* fb = th.mk_and(
            th.term(th.get_function(smtlib::GEQ, i2), b_loc, th.numeral(0, i_s)),
            th.term(th.get_function(smtlib::LEQ, i2),
                    th.term(th.get_function(smtlib::PLUS, i2), x, b_loc),
                    th.numeral(4, i_s)));
        std::vector<TermVariable*> shared{x, y};
        mbp::MbiConfig cfg;
        cfg.verify_interpolant = true;
        mbp::MbiResult mr = mbp::compute_mbi_interpolant(th, fa, fb, shared, {}, cfg);
        CHECK_MSG(mr.status == mbp::MbiStatus::INTERPOLATED && mr.interpolant != nullptr,
                  "MBI LIA forward interpolation failed");

        cfg.reverse_polarity = true;
        mbp::MbiResult mr_rev = mbp::compute_mbi_interpolant(th, fa, fb, shared, {}, cfg);
        CHECK_MSG(mr_rev.status == mbp::MbiStatus::INTERPOLATED && mr_rev.interpolant != nullptr,
                  "MBI LIA reverse CNF interpolation failed");

        // Array + LIA MBI: A: a_arr = store(a0, 0, 7) /\ v = select(a_arr, 0), B: v < 5
        Sort* arr_s = th.get_array_sort(i_s, i_s);
        TermVariable* a0 = th.create_term_variable("a0", arr_s);
        TermVariable* a1 = th.create_term_variable("a1", arr_s);
        TermVariable* v = th.create_term_variable("v", i_s);
        Sort* st_ps[3] = {arr_s, i_s, i_s};
        Sort* sel_ps[2] = {arr_s, i_s};
        Term* fa_arr = th.mk_and(
            th.mk_eq(a1, th.term(th.get_function(smtlib::STORE, st_ps), a0, th.numeral(0, i_s), th.numeral(7, i_s))),
            th.mk_eq(v, th.term(th.get_function(smtlib::SELECT, sel_ps), a1, th.numeral(0, i_s))));
        Term* fb_arr = th.term(th.get_function(smtlib::LT, i2), v, th.numeral(5, i_s));
        std::vector<TermVariable*> sh_arr{v};
        cfg.reverse_polarity = false;
        mbp::MbiResult mr_arr = mbp::compute_mbi_interpolant(th, fa_arr, fb_arr, sh_arr, {}, cfg);
        CHECK_MSG(mr_arr.status == mbp::MbiStatus::INTERPOLATED && mr_arr.interpolant != nullptr,
                  "MBI Array+LIA interpolation failed");

        // Datatype + LIA MBI: A: lst = Cons(hd_loc, Nil) /\ hd_loc >= 10, B: is-Nil(lst) \/ head(lst) < 5
        SortSymbol* dt_sym = th.declare_datatype_symbol("MbiList", 0);
        Sort* dt_s = th.get_sort("MbiList", {}, {});
        DataTypeConstructor d_nil;
        d_nil.name = th.intern_string("MbiNil");
        DataTypeConstructor d_cons;
        d_cons.name = th.intern_string("MbiCons");
        d_cons.selectors = {th.intern_string("mbi_hd"), th.intern_string("mbi_tl")};
        d_cons.selector_sorts = {i_s, dt_s};
        th.register_datatype_constructors(dt_sym, {}, {d_nil, d_cons});

        TermVariable* lst = th.create_term_variable("lst", dt_s);
        TermVariable* hd_loc = th.create_term_variable("hd_loc", i_s);
        FunctionSymbol* f_nil = th.get_function_with_result("MbiNil", {}, dt_s, {});
        Sort* cons_ps[2] = {i_s, dt_s};
        FunctionSymbol* f_cons = th.get_function_with_result("MbiCons", {}, dt_s, cons_ps);
        Sort* dt1[1] = {dt_s};
        FunctionSymbol* f_hd = th.get_function_with_result("mbi_hd", {}, i_s, dt1);
        std::string_view idx_nil[1] = {"MbiNil"};
        FunctionSymbol* f_is_nil = th.get_function_with_result(smtlib::IS, idx_nil, th.bool_sort(), dt1);

        Term* fa_dt = th.mk_and(
            th.mk_eq(lst, th.term(f_cons, hd_loc, th.term(f_nil))),
            th.term(th.get_function(smtlib::GEQ, i2), hd_loc, th.numeral(10, i_s)));
        Term* fb_dt = th.mk_or(
            th.term(f_is_nil, lst),
            th.term(th.get_function(smtlib::LT, i2), th.term(f_hd, lst), th.numeral(5, i_s)));
        std::vector<TermVariable*> sh_dt{lst};
        mbp::MbiResult mr_dt = mbp::compute_mbi_interpolant(th, fa_dt, fb_dt, sh_dt, {}, cfg);
        CHECK_MSG(mr_dt.status == mbp::MbiStatus::INTERPOLATED && mr_dt.interpolant != nullptr,
                  "MBI Datatype+LIA interpolation failed");
    }

    // 2. Spacer `expand_bnd` generalizer over Real & Int inequalities with UNSAT-core shrinking
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun R (Real Real) Bool)
            (assert (forall ((x Real) (y Real)) (=> (and (>= x 0.0) (>= y 0.0) (<= (- x y) 0.0)) (R x y))))
            (assert (forall ((x Real) (y Real)) (=> (and (R x y) (<= y 100.0)) (R (+ x 0.5) (+ y 1.0)))))
            (assert (forall ((x Real) (y Real)) (=> (and (R x y) (> (- x y) 10.0)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        ChcPropSolver prop(prob);
        auto rconsts = collect_problem_rational_constants(prob, 64u);
        TermVariable* x = prob.rels[0].canonical_params[0];
        TermVariable* y = prob.rels[0].canonical_params[1];
        Sort* r_s = th.real_sort();
        Sort* r2[2] = {r_s, r_s};
        // Blocked cube at base: (x - y >= 10.0) /\ (y >= 5.0) -> expand_bnd should weaken (x - y >= 10.0) -> (x - y >= 0.5) or (> 0) / shrink!
        Term* l1 = th.term(th.get_function(smtlib::GEQ, r2),
                           th.term(th.get_function(smtlib::MINUS, r2), x, y),
                           th.constant(Rational::value_of(10, 1), r_s));
        Term* l2 = th.term(th.get_function(smtlib::GEQ, r2), y, th.constant(Rational::value_of(5, 1), r_s));
        std::vector<Term*> cube{l1, l2};
        FarkasIucOutcome out = generalize_farkas_and_weaken(
            th, prop, prob, 0, 0, cube, 1, nullptr, nullptr, /*enable_farkas=*/false,
            &rconsts, /*enable_expand_bnd=*/true);
        CHECK_MSG(out.improved && out.weaken_hits > 0 && !out.lits.empty(),
                  "Expected Real expand_bnd to weaken/shrink cube over problem rational constants");
    }

    // 3. GSpacer `Concretize`: exact sound splitting of multi-variable linear inequality at model values
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun Inv (Int Int) Bool)
            (assert (Inv 0 0))
            (assert (forall ((x Int) (y Int)) (=> (and (Inv x y) (< x 50)) (Inv (+ x 1) (+ y 2)))))
            (assert (forall ((x Int) (y Int)) (=> (and (Inv x y) (> x y)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        ChcGlobalGuide guide(prob);
        TermVariable* x = prob.rels[0].canonical_params[0];
        TermVariable* y = prob.rels[0].canonical_params[1];
        Sort* i_s = th.int_sort();
        Sort* i2[2] = {i_s, i_s};
        // Inequality `x + y <= 10`, split_var = {x}, model = (x=3, y=6) -> expects `x <= 3` and `y <= 6`!
        Term* ineq = th.term(th.get_function(smtlib::LEQ, i2),
                             th.term(th.get_function(smtlib::PLUS, i2), x, y),
                             th.numeral(10, i_s));
        std::vector<Term*> cube{ineq};
        std::vector<TermVariable*> svars{x};
        std::vector<Term*> mvals{th.numeral(3, i_s), th.numeral(6, i_s)};
        std::vector<Term*> conc;
        bool did_split = guide.concretize_pob_cube(0, cube, svars, mvals, conc);
        CHECK_MSG(did_split && conc.size() == 2u, "Expected concretize_pob_cube to split x + y <= 10 into 2 bounds");

        // Verify soundness via SMT: (/\ conc) => (x + y <= 10)
        ChcWorkerSolver w(th, WorkerMode::Standard);
        for (Term* c : conc) w.assert_formula(c);
        w.assert_formula(th.mk_not(ineq));
        CHECK_MSG(w.check_sat() == LBool::UNSAT, "Concretized cube must strictly imply original inequality");
    }

    std::cout << "[PASS] test_spacer_expand_bnd_concretize_and_mbi\n";
    ++g_passed;
}

} // namespace

int run_chc_tests() {
    g_passed = 0;
    test_parser_and_non_horn_rejection();
    test_verifier_solution_and_cex();
    test_preprocessor_and_back_translation();
    test_symex_bfs_dfs_nonlinear_and_bv();
    test_cegar_template_counting_loop_and_octagon();
    test_theories_lra_euf_arrays_adt();
    test_bv_chc_word_level_bitwise_and_nonlinear();
    test_spacer_pdr_and_portfolio_and_incremental();
    test_end_to_end_smtlib2_horn_routing();
    // E1 tests
    test_e1_karr_affine_preanalysis_and_export();
    test_e1_three_var_templates_and_loop_scoring();
    test_e1_whole_tree_joint_template_interp_and_parser();
    // E2 + E3 tests
    test_e2a_disjunctive_cegar_and_multi_cex_refinement();
    test_e2b_incremental_arg_local_invalidation();
    test_e3_linear_loop_acceleration_and_soundness();
    // S1 tests
    test_spacer_s1_prop_solver_and_generalization_and_nonlinear_mbp();
    // E4 tests
    test_e4_bv_arrays_bv_adts_and_preprocessor();
    // S2 tests
    test_s2_adaptive_portfolio_and_cross_module_synergies();
    // Quic3 + Quantified Verifier tests
    test_quant_array_verifier_and_quic3_engine();
    // Native Bit-Level IC3/PDR tests
    test_bit_ic3_native_engine();
    // GSpacer Global Guidance tests
    test_gspacer_anti_unification_and_clustering();
    test_gspacer_convex_closure_and_subsume();
    test_gspacer_spacer_ablation_lia_lra_and_soundness();
    // TPA + k-Induction tests
    test_tpa_and_kind_engines();
    // CHC v3 Integration tests
    test_v3_integration_engines_and_portfolio();
    // CHC v4 Integration tests
    test_v4_integration_and_portfolio();
    // CHC v4.5 Portfolio Observability & Geometric Escalation tests
    test_v45_portfolio_observability_and_escalation();
    // CHC v4.6 Signed BV-to-LIA (Phase 1+2) & -horn CLI Mode tests
    test_bv_signed_and_horn_mode();
    // CHC v4.7 Spacer Farkas/IUC Generalization, Persistent POB Tree & Multi-Step CTP tests
    test_spacer_farkas_iuc_persistent_pob_and_ctp();
    // CHC v4.8 Spacer expand_bnd, GSpacer Conjecture/Concretize & Multi-Theory MBI tests
    test_spacer_expand_bnd_concretize_and_mbi();
    std::cout << "All " << g_passed << " CHC unit tests passed!\n";
    return 0;
}
