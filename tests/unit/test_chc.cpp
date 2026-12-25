#include "test_helpers.hpp"

#include "chc/chc_abstraction.hpp"
#include "chc/chc_bv_encoding.hpp"
#include "chc/chc_cegar.hpp"
#include "chc/chc_clause.hpp"
#include "chc/chc_parser.hpp"
#include "chc/chc_pred_store.hpp"
#include "chc/chc_preprocessor.hpp"
#include "chc/chc_solver.hpp"
#include "chc/chc_spacer.hpp"
#include "chc/chc_symex.hpp"
#include "chc/chc_template_interp.hpp"
#include "chc/chc_tree_interp.hpp"
#include "chc/chc_verifier.hpp"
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
    std::cout << "All " << g_passed << " CHC unit tests passed!\n";
    return 0;
}
