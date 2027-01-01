#include "logic/smtlib_constants.hpp"
#include "logic/theory.hpp"
#include "option/option_map.hpp"
#include "smtlib2/helix_solver.hpp"
#include "smtlib2/smtlib2_parser.hpp"
#include "util/logger.hpp"

#include <cassert>
#include <iostream>
#include <sstream>
#include <string>

using namespace helix;

namespace {

std::string run_smt2(const std::string& script, bool model_check = true) {
    NullLogger logger;
    OptionMap opts(logger);
    opts.set(":print-success", false);
    opts.set(":continue-on-error", false);
    opts.set(":produce-models", true);
    if (model_check) {
        opts.set(":model-check-mode", true);
    }
    HelixSolver solver(opts);
    std::ostringstream out;
    SMTLIB2Parser parser(solver, opts, out);
    int rc = parser.parse_string(script, "<test_specrels>");
    if (rc != 0) {
        std::cerr << "Parse failed (rc=" << rc << ")\n";
        std::abort();
    }
    return out.str();
}

void assert_lines(const std::string& actual, const std::string& expected, const char* label) {
    if (actual != expected) {
        std::cerr << "FAIL [" << label << "]:\nExpected:\n" << expected << "\nActual:\n" << actual << "\n";
        assert(false);
    }
}

void test_partial_order() {
    // Reflexivity violation -> UNSAT
    assert_lines(run_smt2(R"(
        (set-logic ALL)
        (declare-sort S 0)
        (declare-const a S)
        (assert (not ((_ partial-order 0) a a)))
        (check-sat)
    )"), "unsat\n", "po_reflexivity");

    // Transitivity violation -> UNSAT
    assert_lines(run_smt2(R"(
        (set-logic ALL)
        (declare-sort S 0)
        (declare-const a S)
        (declare-const b S)
        (declare-const c S)
        (assert ((_ partial-order 0) a b))
        (assert ((_ partial-order 0) b c))
        (assert (not ((_ partial-order 0) a c)))
        (check-sat)
    )"), "unsat\n", "po_transitivity");

    // Antisymmetry -> equality propagation into UF
    assert_lines(run_smt2(R"(
        (set-logic ALL)
        (declare-sort S 0)
        (declare-fun f (S) Int)
        (declare-const a S)
        (declare-const b S)
        (assert ((_ partial-order 0) a b))
        (assert ((_ partial-order 0) b a))
        (assert (not (= (f a) (f b))))
        (check-sat)
    )"), "unsat\n", "po_antisym_uf");

    // Antisymmetry across 3-cycle -> equality propagation into Int/LinAr
    assert_lines(run_smt2(R"(
        (set-logic ALL)
        (declare-const x Int)
        (declare-const y Int)
        (declare-const z Int)
        (assert ((_ partial-order 0) x y))
        (assert ((_ partial-order 0) y z))
        (assert ((_ partial-order 0) z x))
        (assert (= y (+ x 1)))
        (check-sat)
    )"), "unsat\n", "po_antisym_3cycle_lia");

    // Incomparable elements SAT + model validation
    assert_lines(run_smt2(R"(
        (set-logic ALL)
        (declare-sort S 0)
        (declare-const a S)
        (declare-const b S)
        (declare-const c S)
        (assert ((_ partial-order 0) a b))
        (assert (not ((_ partial-order 0) b a)))
        (assert (not ((_ partial-order 0) a c)))
        (assert (not ((_ partial-order 0) c a)))
        (check-sat)
        (get-value (((_ partial-order 0) a b) ((_ partial-order 0) b a) ((_ partial-order 0) a a)))
    )"),
    "sat\n((((_ partial-order 0) a b) true)\n (((_ partial-order 0) b a) false)\n (((_ partial-order 0) a a) true))\n",
    "po_incomparable_sat");

    // Multiple distinct indices 0 vs 1 + unindexed shorthand
    assert_lines(run_smt2(R"(
        (set-logic ALL)
        (declare-sort S 0)
        (declare-const a S)
        (declare-const b S)
        (assert ((_ partial-order 0) a b))
        (assert (not ((_ partial-order 0) b a)))
        (assert ((_ partial-order 1) b a))
        (assert (not ((_ partial-order 1) a b)))
        (assert (partial-order a b))
        (check-sat)
    )"), "sat\n", "po_multi_index_and_shorthand");

    std::cout << "[PASS] test_partial_order\n";
}

void test_linear_order() {
    // Totality: neither LO(a,b) nor LO(b,a) -> UNSAT
    assert_lines(run_smt2(R"(
        (set-logic ALL)
        (declare-sort S 0)
        (declare-const a S)
        (declare-const b S)
        (assert (not ((_ linear-order 0) a b)))
        (assert (not ((_ linear-order 0) b a)))
        (check-sat)
    )"), "unsat\n", "lo_totality");

    // Strict 3-cycle: ~LO(a,b) & ~LO(b,c) & ~LO(c,a) -> UNSAT
    assert_lines(run_smt2(R"(
        (set-logic ALL)
        (declare-sort S 0)
        (declare-const a S)
        (declare-const b S)
        (declare-const c S)
        (assert (not ((_ linear-order 0) a b)))
        (assert (not ((_ linear-order 0) b c)))
        (assert (not ((_ linear-order 0) c a)))
        (check-sat)
    )"), "unsat\n", "lo_strict_3cycle");

    // Mixed antisymmetry + strict cycle -> UNSAT
    assert_lines(run_smt2(R"(
        (set-logic ALL)
        (declare-sort S 0)
        (declare-const a S)
        (declare-const b S)
        (declare-const c S)
        (assert ((_ linear-order 0) a b))
        (assert (not ((_ linear-order 0) b a)))
        (assert (not ((_ linear-order 0) c b)))
        (assert ((_ linear-order 0) c a))
        (check-sat)
    )"), "unsat\n", "lo_mixed_cycle");

    // Finite interpreted domain (Bool) 3-chain: c < b < a requires 3 distinct Bools -> UNSAT!
    assert_lines(run_smt2(R"(
        (set-logic ALL)
        (declare-const a Bool)
        (declare-const b Bool)
        (declare-const c Bool)
        (assert (not ((_ linear-order 0) a b)))
        (assert (not ((_ linear-order 0) b c)))
        (check-sat)
    )"), "unsat\n", "lo_bool_3chain_unsat");

    // Infinite interpreted domain (Int) strict 3-chain -> SAT with distinct integers & model check!
    assert_lines(run_smt2(R"(
        (set-logic ALL)
        (declare-const x Int)
        (declare-const y Int)
        (declare-const z Int)
        (assert (not ((_ linear-order 0) x y)))
        (assert (not ((_ linear-order 0) y z)))
        (check-sat)
        (get-value ((distinct x y z) ((_ linear-order 0) z y) ((_ linear-order 0) y x) ((_ linear-order 0) z x)))
    )"),
    "sat\n(((distinct x y z) true)\n (((_ linear-order 0) z y) true)\n (((_ linear-order 0) y x) true)\n (((_ linear-order 0) z x) true))\n",
    "lo_int_3chain_sat");

    std::cout << "[PASS] test_linear_order\n";
}

void test_piecewise_linear_order() {
    // Two incomparable elements in separate components -> SAT (unlike LO!)
    assert_lines(run_smt2(R"(
        (set-logic ALL)
        (declare-sort S 0)
        (declare-const a S)
        (declare-const b S)
        (assert (not ((_ piecewise-linear-order 0) a b)))
        (assert (not ((_ piecewise-linear-order 0) b a)))
        (check-sat)
    )"), "sat\n", "plo_disjoint_sat");

    // Two disjoint chains -> SAT, linking them forces comparability -> UNSAT, pop restores SAT!
    assert_lines(run_smt2(R"(
        (set-logic ALL)
        (declare-sort S 0)
        (declare-const a S)
        (declare-const b S)
        (declare-const c S)
        (declare-const d S)
        (assert ((_ piecewise-linear-order 0) a b))
        (assert ((_ piecewise-linear-order 0) c d))
        (assert (not ((_ piecewise-linear-order 0) a c)))
        (assert (not ((_ piecewise-linear-order 0) c a)))
        (check-sat)
        (push 1)
        (assert ((_ piecewise-linear-order 0) b d))
        (check-sat)
        (pop 1)
        (check-sat)
    )"), "sat\nunsat\nsat\n", "plo_link_push_pop");

    // Backtracking inside a single check-sat (tests sound undirected-path explanation!)
    assert_lines(run_smt2(R"(
        (set-logic ALL)
        (declare-sort S 0)
        (declare-const a S)
        (declare-const b S)
        (declare-const c S)
        (declare-const d S)
        (declare-const flag Bool)
        (assert ((_ piecewise-linear-order 0) a b))
        (assert ((_ piecewise-linear-order 0) c d))
        (assert (not ((_ piecewise-linear-order 0) a c)))
        (assert (not ((_ piecewise-linear-order 0) c a)))
        (assert (or ((_ piecewise-linear-order 0) b d) flag))
        (check-sat)
        (get-value (flag))
    )"), "sat\n((flag true))\n", "plo_single_solve_backtrack");

    std::cout << "[PASS] test_piecewise_linear_order\n";
}

void test_tree_order() {
    // Branching tree (common ancestor, incomparable leaves) -> SAT
    assert_lines(run_smt2(R"(
        (set-logic ALL)
        (declare-sort S 0)
        (declare-const root S)
        (declare-const a S)
        (declare-const b S)
        (assert ((_ tree-order 0) root a))
        (assert ((_ tree-order 0) root b))
        (assert (not ((_ tree-order 0) a b)))
        (assert (not ((_ tree-order 0) b a)))
        (check-sat)
    )"), "sat\n", "to_branching_sat");

    // Inverted diamond (common descendant, incomparable ancestors) -> UNSAT
    assert_lines(run_smt2(R"(
        (set-logic ALL)
        (declare-sort S 0)
        (declare-const a S)
        (declare-const b S)
        (declare-const c S)
        (assert ((_ tree-order 0) a c))
        (assert ((_ tree-order 0) b c))
        (assert (not ((_ tree-order 0) a b)))
        (assert (not ((_ tree-order 0) b a)))
        (check-sat)
    )"), "unsat\n", "to_inverted_diamond_unsat");

    // Z3 choice-axiom test: TO(x,z) & TO(y,z) & TO(u,x) & TO(y,v) & ~TO(u,v) entails TO(y,x)!
    assert_lines(run_smt2(R"(
        (set-logic ALL)
        (declare-sort S 0)
        (declare-const x S)
        (declare-const y S)
        (declare-const z S)
        (declare-const u S)
        (declare-const v S)
        (assert ((_ tree-order 0) x z))
        (assert ((_ tree-order 0) y z))
        (assert ((_ tree-order 0) u x))
        (assert ((_ tree-order 0) y v))
        (assert (not ((_ tree-order 0) u v)))
        (check-sat)
        (get-value (((_ tree-order 0) y x) ((_ tree-order 0) u v)))
        (push 1)
        (assert (not ((_ tree-order 0) y x)))
        (check-sat)
        (pop 1)
    )"),
    "sat\n((((_ tree-order 0) y x) true)\n (((_ tree-order 0) u v) false))\nunsat\n",
    "to_choice_entailment");

    // Fixpoint deduction + antisymmetry propagation into UF
    assert_lines(run_smt2(R"(
        (set-logic ALL)
        (declare-sort S 0)
        (declare-fun g (S) Int)
        (declare-const a S)
        (declare-const b S)
        (declare-const c S)
        (declare-const d S)
        (assert ((_ tree-order 0) a c))
        (assert ((_ tree-order 0) b c))
        (assert ((_ tree-order 0) b d))
        (assert (not ((_ tree-order 0) a d)))
        (assert ((_ tree-order 0) a b))
        (assert (not (= (g a) (g b))))
        (check-sat)
    )"), "unsat\n", "to_fixpoint_antisym_uf");

    std::cout << "[PASS] test_tree_order\n";
}

void test_transitive_closure() {
    // Inclusion & multi-hop transitivity -> UNSAT
    assert_lines(run_smt2(R"(
        (set-logic ALL)
        (declare-sort S 0)
        (declare-fun R (S S) Bool)
        (declare-const a S)
        (declare-const b S)
        (declare-const c S)
        (declare-const d S)
        (assert (R a b))
        (assert (R b c))
        (assert (R c d))
        (assert (not ((_ transitive-closure R) a d)))
        (check-sat)
    )"), "unsat\n", "tc_multihop_unsat");

    // Non-empty path semantics: TC(R)(a, a) can be FALSE even when R(a, b) holds!
    assert_lines(run_smt2(R"(
        (set-logic ALL)
        (declare-sort S 0)
        (declare-fun R (S S) Bool)
        (declare-const a S)
        (declare-const b S)
        (assert (R a b))
        (assert (not ((_ transitive-closure R) a a)))
        (assert (not ((_ transitive-closure R) b a)))
        (check-sat)
        (get-value (((_ transitive-closure R) a b) ((_ transitive-closure R) a a) ((_ transitive-closure R) b a)))
    )"),
    "sat\n((((_ transitive-closure R) a b) true)\n (((_ transitive-closure R) a a) false)\n (((_ transitive-closure R) b a) false))\n",
    "tc_irreflexive_sat");

    // Witness unfolding: TC(R)(a, b) & ~R(a, b) -> SAT (synthesizes intermediate node!)
    assert_lines(run_smt2(R"(
        (set-logic ALL)
        (declare-sort S 0)
        (declare-fun R (S S) Bool)
        (declare-const a S)
        (declare-const b S)
        (assert ((_ transitive-closure R) a b))
        (assert (not (R a b)))
        (assert (not ((_ transitive-closure R) b a)))
        (check-sat)
        (get-value (((_ transitive-closure R) a b) (R a b) ((_ transitive-closure R) b a)))
    )"),
    "sat\n((((_ transitive-closure R) a b) true)\n ((R a b) false)\n (((_ transitive-closure R) b a) false))\n",
    "tc_unfold_sat");

    // Finite-domain (3-element datatype) cyclic witness refutation -> UNSAT!
    assert_lines(run_smt2(R"(
        (set-logic ALL)
        (declare-datatypes ((Node 0)) (((A) (B) (C))))
        (declare-fun R (Node Node) Bool)
        (assert ((_ transitive-closure R) A B))
        (assert ((_ transitive-closure R) C B))
        (assert (not (R A B)))
        (assert (not (R C B)))
        (assert (not (R B B)))
        (check-sat)
    )"), "unsat\n", "tc_finite_domain_cyclic_unsat");

    // define-fun base relation: positive 2-step -> SAT, 1-step negation -> UNSAT, 2-step negation -> UNKNOWN (sound!)
    assert_lines(run_smt2(R"(
        (set-logic ALL)
        (define-fun succ ((x Int) (y Int)) Bool (= y (+ x 1)))
        (push 1)
        (assert ((_ transitive-closure succ) 1 3))
        (check-sat)
        (pop 1)
        (push 1)
        (assert (not ((_ transitive-closure succ) 1 2)))
        (check-sat)
        (pop 1)
        (push 1)
        (assert (not ((_ transitive-closure succ) 1 3)))
        (check-sat)
        (pop 1)
    )"), "sat\nunsat\nunknown\n", "tc_defined_base_soundness");

    // Nested qualified TC over tree-order: TC(tree-order 0) <=> tree-order 0
    assert_lines(run_smt2(R"(
        (set-logic ALL)
        (declare-sort S 0)
        (declare-const a S)
        (declare-const b S)
        (declare-const c S)
        (assert ((_ transitive-closure ((_ tree-order 0) (S S) Bool)) a c))
        (assert ((_ tree-order 0) b c))
        (assert (not ((_ tree-order 0) a b)))
        (assert (not ((_ tree-order 0) b a)))
        (check-sat)
    )"), "unsat\n", "tc_nested_tree_order_unsat");

    // Incremental assumptions + unsat core
    {
        NullLogger logger;
        OptionMap opts(logger);
        opts.set(":print-success", false);
        opts.set(":continue-on-error", false);
        opts.set(":produce-unsat-assumptions", true);
        HelixSolver solver(opts);
        std::ostringstream out;
        SMTLIB2Parser parser(solver, opts, out);
        int rc = parser.parse_string(R"(
            (set-logic ALL)
            (declare-sort S 0)
            (declare-const a S)
            (declare-const b S)
            (declare-const c S)
            (declare-const p1 Bool)
            (declare-const p2 Bool)
            (declare-const p3 Bool)
            (assert (=> p1 ((_ partial-order 0) a b)))
            (assert (=> p2 ((_ partial-order 0) b c)))
            (assert (=> p3 (not ((_ partial-order 0) a c))))
            (check-sat-assuming (p1 p2))
            (check-sat-assuming (p1 p2 p3))
        )", "<test_specrels_assump>");
        if (rc != 0) {
            std::cerr << "Parse failed in assump test (rc=" << rc << ")\n";
            std::abort();
        }
        assert_lines(out.str(), "sat\nunsat\n", "specrels_assumptions");
    }

    std::cout << "[PASS] test_transitive_closure\n";
}

} // namespace

int run_specrels_tests() {
    test_partial_order();
    test_linear_order();
    test_piecewise_linear_order();
    test_tree_order();
    test_transitive_closure();
    std::cout << "All special relations unit tests passed!\n";
    return 0;
}
