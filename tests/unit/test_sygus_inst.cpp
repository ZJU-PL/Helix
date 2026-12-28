#include "logic/logics.hpp"
#include "logic/smtlib_constants.hpp"
#include "option/option_map.hpp"
#include "smtlib2/helix_solver.hpp"
#include "smtlib2/smtlib2_parser.hpp"
#include "util/logger.hpp"

#include <cstdlib>
#include <iostream>
#include <sstream>
#include <string>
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

namespace {

int g_passed = 0;

struct SilentLogger : public LogProxy {
    SilentLogger() { set_loglevel(LOGLEVEL_OFF); }
    void log(int, const std::string&) override {}
};

// Parses and executes an SMT-LIB 2 script and returns all check-sat responses ("sat"/"unsat"/"unknown").
std::vector<std::string> run_smtlib(const std::string& script_text,
                                    const std::vector<std::pair<std::string, std::string>>& opts = {}) {
    SilentLogger log;
    OptionMap options(log, false);
    options.set(":print-success", false);
    options.set(":timeout", int64_t{5000});
    for (const auto& [k, v] : opts) {
        options.set_from_string(k, v);
    }
    HelixSolver solver(options);
    std::ostringstream out;
    SMTLIB2Parser parser(solver, options, out);
    parser.parse_string(script_text);

    std::vector<std::string> results;
    std::istringstream iss(out.str());
    std::string line;
    while (std::getline(iss, line)) {
        if (!line.empty() && line.back() == '\r') line.pop_back();
        if (line == "sat" || line == "unsat" || line == "unknown") {
            results.push_back(line);
        }
    }
    return results;
}

std::string run_one(const std::string& script_text,
                    const std::vector<std::pair<std::string, std::string>>& opts = {}) {
    SilentLogger log;
    OptionMap options(log, false);
    options.set(":print-success", false);
    options.set(":timeout", int64_t{5000});
    for (const auto& [k, v] : opts) {
        options.set_from_string(k, v);
    }
    HelixSolver solver(options);
    std::ostringstream out;
    SMTLIB2Parser parser(solver, options, out);
    parser.parse_string(script_text);

    std::vector<std::string> results;
    std::istringstream iss(out.str());
    std::string line;
    while (std::getline(iss, line)) {
        if (!line.empty() && line.back() == '\r') line.pop_back();
        if (line == "sat" || line == "unsat" || line == "unknown") {
            results.push_back(line);
        }
    }
    if (results.size() != 1) {
        std::cerr << "Unexpected output (" << results.size() << " results):\n"
                  << out.str() << "\nFor script:\n" << script_text << "\n";
        std::exit(1);
    }
    return results[0];
}

// -----------------------------------------------------------------------------
// Test 1: Quantified NIA (UNSAT refutation + SAT via ~ce_lit)
// -----------------------------------------------------------------------------
void test_quantified_nia() {
    // 1a. Refuted by x = 0 in AUTO and ONLY.
    {
        const std::string q = R"(
            (set-logic NIA)
            (assert (forall ((x Int)) (> (* x x) 0)))
            (check-sat)
        )";
        CHECK(run_one(q, {{":sygus-inst", "auto"}}) == "unsat");
        CHECK(run_one(q, {{":sygus-inst", "only"}}) == "unsat");
    }

    // 1b. Refuted by x = 2 (nonlinear equality).
    {
        const std::string q = R"(
            (set-logic NIA)
            (assert (forall ((x Int)) (not (= (* x x) 4))))
            (check-sat)
        )";
        CHECK(run_one(q, {{":sygus-inst", "auto"}}) == "unsat");
        CHECK(run_one(q, {{":sygus-inst", "only"}}) == "unsat");
    }

    // 1c. Multi-variable NIA refutation: x + y = 5 /\ x * y = 6 (x=2, y=3).
    {
        const std::string q = R"(
            (set-logic NIA)
            (assert (forall ((x Int) (y Int)) (not (and (= (+ x y) 5) (= (* x y) 6)))))
            (check-sat)
        )";
        CHECK(run_one(q, {{":sygus-inst", "only"}}) == "unsat");
    }

    // 1d. Bounded NIA proven SAT via ~ce_lit + evaluation unfolding!
    {
        const std::string q = R"(
            (set-logic NIA)
            (assert (forall ((x Int)) (=> (and (>= x 0) (<= x 2)) (< (* x x) 5))))
            (check-sat)
        )";
        CHECK(run_one(q, {{":sygus-inst", "only"}, {":sygus-inst-mode", "priority-eval"}}) == "sat");
        CHECK(run_one(q, {{":sygus-inst", "auto"}, {":sygus-inst-mode", "priority-inst"}}) == "sat");
    }

    // 1e. Unbounded NIA valid formula: forall x. x * x >= 0 -> SAT via NonlinearSolve forcing ~ce_lit.
    {
        const std::string q = R"(
            (set-logic NIA)
            (assert (forall ((x Int)) (>= (* x x) 0)))
            (check-sat)
        )";
        std::string r = run_one(q, {{":sygus-inst", "only"}});
        CHECK(r == "sat" || r == "unknown"); // Never unsound unsat!
    }

    std::cout << "[PASS] test_quantified_nia\n";
    ++g_passed;
}

// -----------------------------------------------------------------------------
// Test 2: Quantified FloatingPoint (UNSAT folding + sound SAT guard)
// -----------------------------------------------------------------------------
void test_quantified_fp() {
    // 2a. forall x : Float16. fp.eq(x, x) -> UNSAT (refuted by NaN).
    {
        const std::string q = R"(
            (set-logic FP)
            (assert (forall ((x Float16)) (fp.eq x x)))
            (check-sat)
        )";
        CHECK(run_one(q, {{":sygus-inst", "only"}}) == "unsat");
        CHECK(run_one(q, {{":sygus-inst", "auto"}}) == "unsat");
    }

    // 2b. forall x : Float16. not (fp.isNaN x) -> UNSAT.
    {
        const std::string q = R"(
            (set-logic FP)
            (assert (forall ((x Float16)) (not (fp.isNaN x))))
            (check-sat)
        )";
        CHECK(run_one(q, {{":sygus-inst", "only"}}) == "unsat");
    }

    // 2c. forall x : Float16. fp.leq (fp.neg x) x -> UNSAT (refuted by -1.0 / -oo).
    {
        const std::string q = R"(
            (set-logic FP)
            (assert (forall ((x Float16)) (fp.leq (fp.neg x) x)))
            (check-sat)
        )";
        CHECK(run_one(q, {{":sygus-inst", "only"}}) == "unsat");
    }

    // 2d. Valid quantified FP formula: must NEVER return unsat; auto solves sat via BvQuantSolver.
    {
        const std::string q = R"(
            (set-logic FP)
            (assert (forall ((x Float16)) (=> (not (fp.isNaN x)) (fp.eq x x))))
            (check-sat)
        )";
        CHECK(run_one(q, {{":sygus-inst", "auto"}}) == "sat");
        std::string r_only = run_one(q, {{":sygus-inst", "only"}});
        CHECK(r_only != "unsat");
    }

    std::cout << "[PASS] test_quantified_fp\n";
    ++g_passed;
}

// -----------------------------------------------------------------------------
// Test 3: Quantified BitVectors under :sygus-inst=only
// -----------------------------------------------------------------------------
void test_quantified_bv() {
    // 3a. Negated existential: not (exists x : BV32. x != 12) -> UNSAT.
    {
        const std::string q = R"(
            (set-logic BV)
            (assert (not (exists ((x (_ BitVec 32))) (not (= x (_ bv12 32))))))
            (check-sat)
        )";
        CHECK(run_one(q, {{":sygus-inst", "only"}}) == "unsat");
    }

    // 3b. Symbolic BV synthesis of instantiation term (bvneg a):
    //     forall x : BV8. (bvadd a x) != 0 -> UNSAT via x := (bvneg a)!
    {
        const std::string q = R"(
            (set-logic BV)
            (declare-const a (_ BitVec 8))
            (assert (forall ((x (_ BitVec 8))) (not (= (bvadd a x) (_ bv0 8)))))
            (check-sat)
        )";
        CHECK(run_one(q, {{":sygus-inst", "only"}, {":sygus-inst-scope", "both"}}) == "unsat");
    }

    // 3c. Bitwise mask refutation: forall x : BV4. (bvand x #b0011) != #b0010 -> UNSAT.
    {
        const std::string q = R"(
            (set-logic BV)
            (assert (forall ((x (_ BitVec 4))) (not (= (bvand x #b0011) #b0010))))
            (check-sat)
        )";
        CHECK(run_one(q, {{":sygus-inst", "only"}}) == "unsat");
    }

    std::cout << "[PASS] test_quantified_bv\n";
    ++g_passed;
}

// -----------------------------------------------------------------------------
// Test 4: Quantified LIA, Bool SAT termination via ~ce_lit, and guarded quantifiers
// -----------------------------------------------------------------------------
void test_quantified_lia_and_sat_termination() {
    // 4a. Bool quantifier proven SAT via ~ce_lit: forall b : Bool. f(b) = (not b).
    {
        const std::string q = R"(
            (set-logic ALL)
            (declare-fun f (Bool) Bool)
            (assert (forall ((b Bool)) (= (f b) (not b))))
            (check-sat)
        )";
        CHECK(run_one(q, {{":sygus-inst", "only"}}) == "sat");
    }

    // 4b. LIA symbolic ground instantiation (+ c 1) built from IN-scope ground term `c`.
    {
        const std::string q = R"(
            (set-logic LIA)
            (declare-const c Int)
            (assert (forall ((x Int)) (not (= x (+ c 1)))))
            (check-sat)
        )";
        CHECK(run_one(q, {{":sygus-inst", "only"}, {":sygus-inst-scope", "in"}}) == "unsat");
    }

    // 4c. Guarded quantifier (inactive guard -> SAT; forced active guard -> UNSAT).
    {
        const std::string q_sat = R"(
            (set-logic LIA)
            (declare-const p Bool)
            (assert (or p (forall ((x Int)) (not (= x 0)))))
            (check-sat)
        )";
        CHECK(run_one(q_sat, {{":sygus-inst", "only"}}) == "sat");

        const std::string q_unsat = R"(
            (set-logic LIA)
            (declare-const p Bool)
            (assert (or p (forall ((x Int)) (not (= x 0)))))
            (assert (not p))
            (check-sat)
        )";
        CHECK(run_one(q_unsat, {{":sygus-inst", "only"}}) == "unsat");
    }

    // 4d. Skolem isolation soundness: P(x) /\ ~P(x) -> UNSAT; bare forall x. P(x) must NOT return unsat.
    {
        const std::string q_contra = R"(
            (set-logic UFLIA)
            (declare-fun P (Int) Bool)
            (assert (forall ((x Int)) (P x)))
            (assert (forall ((x Int)) (not (P x))))
            (check-sat)
        )";
        CHECK(run_one(q_contra, {{":sygus-inst", "only"}}) == "unsat");

        const std::string q_open = R"(
            (set-logic UFLIA)
            (declare-fun P (Int) Bool)
            (assert (forall ((x Int)) (P x)))
            (check-sat)
        )";
        CHECK(run_one(q_open, {{":sygus-inst", "only"}}) != "unsat");
    }

    // 4e. Distinct guarded quantifiers sharing identical inst_body (forall vs not-exists):
    //     must track emitted instances per quantifier entry so eval-unfolding is never emitted
    //     for a quantifier whose own guarded instantiation was not asserted!
    {
        const std::string q_guarded_dup = R"(
            (set-logic ALL)
            (declare-fun P (Bool) Bool)
            (declare-const g Bool)
            (assert (or g (forall ((b Bool)) (P b))))
            (assert (or (not g) (not (exists ((b Bool)) (not (P b))))))
            (assert (not (P true)))
            (assert (P false))
            (check-sat)
        )";
        CHECK(run_one(q_guarded_dup, {{":sygus-inst", "only"}}) == "unsat");
        CHECK(run_one(q_guarded_dup, {{":sygus-inst", "only"}, {":sygus-inst-mode", "priority-eval"}}) == "unsat");
    }

    // 4f. Distinct guarded quantifiers with different arities sharing identical inst_body:
    //     forall ((b Bool)) (P b) vs forall ((b Bool) (u Bool)) (P b).
    {
        const std::string q_guarded_arity = R"(
            (set-logic ALL)
            (declare-fun P (Bool) Bool)
            (declare-const g Bool)
            (assert (or g (forall ((b Bool)) (P b))))
            (assert (or (not g) (forall ((b Bool) (u Bool)) (P b))))
            (assert (not (P true)))
            (assert (P false))
            (check-sat)
        )";
        CHECK(run_one(q_guarded_arity, {{":sygus-inst", "only"}}) == "unsat");
        CHECK(run_one(q_guarded_arity, {{":sygus-inst", "only"}, {":sygus-inst-mode", "priority-eval"}}) == "unsat");
    }

    std::cout << "[PASS] test_quantified_lia_and_sat_termination\n";
    ++g_passed;
}

// -----------------------------------------------------------------------------
// Test 5: Quantified Arrays, Datatypes (incl. non-well-founded), and Strings
// -----------------------------------------------------------------------------
void test_quantified_arrays_dt_strings() {
    // 5a. Nested constant Array refutation: forall a : (Array Int (Array Int Int)). r = a -> UNSAT.
    {
        const std::string q = R"(
            (set-logic ALL)
            (declare-fun r () (Array Int (Array Int Int)))
            (assert (forall ((a (Array Int (Array Int Int)))) (= r a)))
            (check-sat)
        )";
        CHECK(run_one(q, {{":sygus-inst", "only"}}) == "unsat");
    }

    // 5b. Array select refutation with OUT-scope index 3.
    {
        const std::string q = R"(
            (set-logic AUFLIA)
            (declare-const arr (Array Int Int))
            (assert (= (select arr 3) 7))
            (assert (forall ((i Int)) (distinct (select arr i) 7)))
            (check-sat)
        )";
        CHECK(run_one(q, {{":sygus-inst", "only"}, {":sygus-inst-scope", "both"}}) == "unsat");
    }

    // 5c. Datatypes: UNSAT refutation via (succ zero) and SAT termination via exhaustive testers.
    {
        const std::string q_unsat = R"(
            (set-logic ALL)
            (declare-datatypes ((Nat 0)) (((zero) (succ (pred Nat)))))
            (assert (forall ((n Nat)) (not ((_ is succ) n))))
            (check-sat)
        )";
        CHECK(run_one(q_unsat, {{":sygus-inst", "only"}}) == "unsat");

        const std::string q_sat = R"(
            (set-logic ALL)
            (declare-datatypes ((Nat 0)) (((zero) (succ (pred Nat)))))
            (assert (forall ((n Nat)) (or ((_ is zero) n) ((_ is succ) n))))
            (check-sat)
        )";
        CHECK(run_one(q_sat, {{":sygus-inst", "only"}}) == "sat");
    }

    // 5d. Non-well-founded DT grammar safety (uninhabited uninterpreted sort inside DT):
    //     must safely skip non-well-founded grammar without crashing and still solve via E-matching/fallback.
    {
        const std::string q_nwf = R"(
            (set-logic ALL)
            (declare-sort A 0)
            (declare-datatypes ((Wrap 0)) (((mk (val A)))))
            (declare-datatypes ((Unit 0)) (((U))))
            (declare-fun g (Wrap Unit) Unit)
            (assert (forall ((w Wrap)) (forall ((u Unit)) (distinct U (g w U)))))
            (check-sat)
        )";
        CHECK(run_one(q_nwf, {{":sygus-inst", "on"}}) == "unsat");
        // Under ONLY, non-well-founded grammar is cleanly skipped without crashing.
        std::string r_only = run_one(q_nwf, {{":sygus-inst", "only"}});
        CHECK(r_only != "sat");
    }

    // 5e. Quantified Strings: empty-string refutation and substring/concat refutation.
    {
        const std::string q_len = R"(
            (set-logic ALL)
            (assert (forall ((s String)) (> (str.len s) 0)))
            (check-sat)
        )";
        CHECK(run_one(q_len, {{":sygus-inst", "only"}}) == "unsat");

        const std::string q_cat = R"(
            (set-logic ALL)
            (assert (forall ((s String)) (not (= (str.++ s "a") "ba"))))
            (check-sat)
        )";
        CHECK(run_one(q_cat, {{":sygus-inst", "only"}}) == "unsat");
    }

    // 5f. Uninterpreted sort with OUT-scope ground constants.
    {
        const std::string q_uf = R"(
            (set-logic ALL)
            (declare-sort I 0)
            (declare-const e I)
            (declare-const ex I)
            (declare-const t I)
            (assert (distinct e ex))
            (assert (forall ((xt I)) (= xt t)))
            (check-sat)
        )";
        CHECK(run_one(q_uf, {{":sygus-inst", "only"}, {":sygus-inst-scope", "both"}}) == "unsat");
    }

    std::cout << "[PASS] test_quantified_arrays_dt_strings\n";
    ++g_passed;
}

// -----------------------------------------------------------------------------
// Test 6: Modes, scopes, term selection options, and incremental push()/pop()
// -----------------------------------------------------------------------------
void test_options_and_incremental_push_pop() {
    // 6a. Exercise all mode / scope / term-sel combinations.
    {
        const std::string q = R"(
            (set-logic NIA)
            (declare-const a Int)
            (assert (= a 3))
            (assert (forall ((x Int)) (not (= (* x x) (* a a)))))
            (check-sat)
        )";
        for (const char* mode : {"priority-inst", "priority-eval", "interleave"}) {
            for (const char* scope : {"in", "out", "both"}) {
                for (const char* sel : {"min", "max", "both"}) {
                    CHECK(run_one(q, {
                                         {":sygus-inst", "only"},
                                         {":sygus-inst-mode", mode},
                                         {":sygus-inst-scope", scope},
                                         {":sygus-inst-term-sel", sel},
                                     }) == "unsat");
                }
            }
        }
    }

    // 6b. Incremental push/pop: level-0 quantifier initialized at level 1, then popped and re-checked at level 0!
    {
        const std::string q = R"(
            (set-logic ALL)
            (declare-fun f (Bool) Bool)
            (assert (forall ((b Bool)) (= (f b) (not b))))
            (push 1)
            (assert (= (f true) true))
            (check-sat)
            (pop 1)
            (check-sat)
            (push 1)
            (assert (= (f false) false))
            (check-sat)
            (pop 1)
            (check-sat)
        )";
        auto res = run_smtlib(q, {{":sygus-inst", "only"}});
        CHECK(res.size() == 4);
        CHECK(res[0] == "unsat");
        CHECK(res[1] == "sat");
        CHECK(res[2] == "unsat");
        CHECK(res[3] == "sat");
    }

    // 6c. Level-0 SAT -> push() + conflicting constraint -> UNSAT -> pop() -> SAT again!
    {
        const std::string q = R"(
            (set-logic NIA)
            (assert (forall ((x Int)) (=> (and (>= x 0) (<= x 2)) (< (* x x) 5))))
            (check-sat)
            (push 1)
            (assert (forall ((x Int)) (> (* x x) 0)))
            (check-sat)
            (pop 1)
            (check-sat)
        )";
        auto res = run_smtlib(q, {{":sygus-inst", "only"}, {":sygus-inst-mode", "priority-eval"}});
        CHECK(res.size() == 3);
        CHECK(res[0] == "sat");
        CHECK(res[1] == "unsat");
        CHECK(res[2] == "sat");
    }

    // 6d. Nested push/pop with quantifier added only inside inner scope.
    {
        const std::string q = R"(
            (set-logic NIRA)
            (push 1)
            (assert (exists ((q0 Int) (q1 Bool) (q2 Bool)) (= (= 0 q0) (= q1 q2))))
            (push 1)
            (pop 1)
            (pop 1)
            (check-sat)
        )";
        CHECK(run_one(q, {{":sygus-inst", "only"}}) == "sat");
    }

    // 6e. Incremental multi-check-sat WITHOUT push()/pop():
    //     1st check-sat exhausts SyGuS-Inst rounds (unknown); 2nd check-sat after asserting a
    //     refutable NIA quantifier must reset rounds_ and return unsat!
    {
        const std::string q = R"(
            (set-logic UFNIA)
            (declare-fun P (Int) Bool)
            (assert (forall ((x Int)) (P x)))
            (check-sat)
            (assert (forall ((y Int)) (> (* y y) 0)))
            (check-sat)
        )";
        auto res = run_smtlib(q, {{":sygus-inst", "only"}});
        CHECK(res.size() == 2);
        CHECK(res[0] == "unknown");
        CHECK(res[1] == "unsat");
    }

    std::cout << "[PASS] test_options_and_incremental_push_pop\n";
    ++g_passed;
}

} // namespace

int run_sygus_inst_tests() {
    test_quantified_nia();
    test_quantified_fp();
    test_quantified_bv();
    test_quantified_lia_and_sat_termination();
    test_quantified_arrays_dt_strings();
    test_options_and_incremental_push_pop();
    std::cout << "All " << g_passed << " SyGuS-Inst unit test suites passed.\n";
    return 0;
}
