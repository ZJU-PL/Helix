#include "logic/smtlib_constants.hpp"
#include "logic/theory.hpp"
#include "smtlib2/helix_solver.hpp"
#include "sygus/cegis_core_connective.hpp"
#include "sygus/sygus_abduct.hpp"
#include "sygus/sygus_grammar.hpp"

#include <cstdlib>
#include <iostream>
#include <string>
#include <unordered_set>
#include <vector>

using namespace helix;
using namespace helix::sygus;

#define ABD_CHECK(cond)                                                                     \
    do {                                                                                    \
        if (!(cond)) {                                                                      \
            std::cerr << "CHECK FAILED at " << __FILE__ << ":" << __LINE__ << ": " #cond    \
                      << "\n";                                                              \
            std::exit(1);                                                                   \
        }                                                                                   \
    } while (0)

static int g_passed = 0;

static Term* mk_bin(Theory& th, std::string_view op, Term* a, Term* b) {
    Term* args[2] = {a, b};
    return th.term(op, args);
}

static Term* mk_un(Theory& th, std::string_view op, Term* a) {
    Term* args[1] = {a};
    return th.term(op, args);
}

static bool contains_op(const Term* root, std::string_view op_name) {
    if (!root) return false;
    std::unordered_set<const Term*> visited;
    std::vector<const Term*> st{root};
    while (!st.empty()) {
        const Term* t = st.back();
        st.pop_back();
        if (!t || !visited.insert(t).second) continue;
        if (t->is_application()) {
            const auto* app = t->as_app();
            if (app->function()->name() == op_name) return true;
            for (Term* p : app->parameters()) st.push_back(p);
        } else if (t->is_annotated()) {
            st.push_back(t->as_annot()->subterm());
        } else if (t->is_let()) {
            st.push_back(t->as_let()->subterm());
            for (Term* v : t->as_let()->values()) st.push_back(v);
        }
    }
    return false;
}

// ---------------------------------------------------------------------------
// 1. CoreIndexTrie subset-subsumption unit tests
// ---------------------------------------------------------------------------
static void test_core_index_trie() {
    CoreIndexTrie trie;
    ABD_CHECK(trie.empty());
    ABD_CHECK(trie.insert({2, 5}));
    ABD_CHECK(trie.size() == 1);
    ABD_CHECK(trie.contains_subset_of({0, 2, 3, 5, 7}));
    ABD_CHECK(!trie.contains_subset_of({0, 2, 3, 7}));
    ABD_CHECK(trie.would_trigger({0, 2, 3}, 5));
    ABD_CHECK(!trie.would_trigger({0, 2, 3}, 4));

    // Inserting a superset is subsumed (no-op).
    ABD_CHECK(!trie.insert({1, 2, 5, 8}));
    ABD_CHECK(trie.size() == 1);

    // Inserting a stricter subset replaces the superset.
    ABD_CHECK(trie.insert({5}));
    ABD_CHECK(trie.size() == 1);
    ABD_CHECK(trie.contains_subset_of({5}));
    ABD_CHECK(trie.would_trigger({1, 2}, 5));

    std::cout << "[PASS] test_core_index_trie\n";
    ++g_passed;
}

// ---------------------------------------------------------------------------
// 2. LIA & LRA abduction with default grammar, core-connective conjunction,
//    define-fun axioms/goals, and get-abduct-next strength filtering!
// ---------------------------------------------------------------------------
static void test_lia_and_lra_abduction() {
    // 2a. Multi-axiom LIA abduction (modeled on bounded-interval core-connective case)
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        Term* n = th.term(th.declare_fun("n", {}, th.int_sort()));
        Term* m = th.term(th.declare_fun("m", {}, th.int_sort()));
        Term* x = th.term(th.declare_fun("x", {}, th.int_sort()));
        Term* y = th.term(th.declare_fun("y", {}, th.int_sort()));

        std::vector<Term*> axioms = {
            mk_bin(th, smtlib::GEQ, n, th.numeral("1")),
            mk_bin(th, smtlib::LEQ, n, x),
            mk_bin(th, smtlib::LEQ, x, mk_bin(th, smtlib::PLUS, n, th.numeral("5"))),
            mk_bin(th, smtlib::LEQ, th.numeral("1"), y),
            mk_bin(th, smtlib::LEQ, y, m),
        };
        Term* goal = th.mk_not(mk_bin(th, smtlib::LT, x, y));

        SygusAbductOptions opts;
        opts.check_abducts = true;
        opts.filter_mode = SygusFilterSolMode::STRONG;
        SygusAbductSolver solver(th, opts);

        AbductResult r1 = solver.get_abduct("A", axioms, goal);
        ABD_CHECK(r1.status == LBool::SAT && r1.abduct != nullptr);
        ABD_CHECK(solver.stats().used_core_connective);
        ABD_CHECK(SygusAbductSolver::check_abduct(th, axioms, goal, r1.abduct));

        // get-abduct-next returns another valid non-stronger abduct!
        AbductResult r2 = solver.get_abduct_next();
        ABD_CHECK(r2.status == LBool::SAT && r2.abduct != nullptr);
        ABD_CHECK(r2.abduct != r1.abduct);
        ABD_CHECK(SygusAbductSolver::check_abduct(th, axioms, goal, r2.abduct));
    }

    // 2b. Multiple get-abduct-next with define-fun wrappers (0-ary define-fun axioms & goal)
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        Term* y = th.term(th.declare_fun("y", {}, th.int_sort()));
        Term* x = th.term(th.declare_fun("x", {}, th.int_sort()));
        Term* z = th.term(th.declare_fun("z", {}, th.int_sort()));

        FunctionSymbol* def0 = th.define_fun("x0", {}, th.bool_sort(),
                                             mk_bin(th, smtlib::LEQ, th.numeral("0"), y));
        Term* sum3_args[3] = {z, y, x};
        FunctionSymbol* def1 = th.define_fun("x1", {}, th.int_sort(),
                                             th.term(smtlib::PLUS, sum3_args));
        FunctionSymbol* def2 = th.define_fun("x2", {}, th.bool_sort(),
                                             mk_bin(th, smtlib::LEQ, th.numeral("0"), th.term(def1)));

        std::vector<Term*> axioms = {th.term(def0)};
        Term* goal = th.term(def2);

        SygusAbductOptions opts;
        opts.check_abducts = true;
        opts.filter_mode = SygusFilterSolMode::STRONG;
        SygusAbductSolver solver(th, opts);

        std::vector<Term*> sols;
        AbductResult r = solver.get_abduct("abd", axioms, goal);
        for (int k = 0; k < 3 && r.status == LBool::SAT; ++k) {
            ABD_CHECK(r.abduct != nullptr);
            ABD_CHECK(SygusAbductSolver::check_abduct(th, axioms, goal, r.abduct));
            sols.push_back(r.abduct);
            if (k < 2) r = solver.get_abduct_next();
        }
        ABD_CHECK(sols.size() == 3);
    }

    // 2c. Multi-atom conjunction required: `goal = (and (>= x 1) (>= y 1))` with grammar
    //     allowing only single-variable inequalities + `and` (proves CegisCoreConnective
    //     combines multiple atoms via unsat cores and backtracks past false cores!).
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        Term* x = th.term(th.declare_fun("x", {}, th.int_sort()));
        Term* y = th.term(th.declare_fun("y", {}, th.int_sort()));

        // Side condition makes `(<= x 0)` inconsistent with axioms when combined with `(>= x 2)`
        // and forces a 2-atom conjunction `(>= x 1) /\ (>= y 1)`.
        std::vector<Term*> axioms = {mk_bin(th, smtlib::LEQ, x, th.numeral("10"))};
        Term* goal = mk_bin(th, smtlib::AND,
                            mk_bin(th, smtlib::GEQ, x, th.numeral("1")),
                            mk_bin(th, smtlib::GEQ, y, th.numeral("1")));

        SygusGrammar g;
        NtId nb = g.add_nonterminal("Start", th.bool_sort());
        g.start_nt = nb;
        g.add_rule(nb, GrammarRule::make_op(smtlib::AND, {nb, nb}));
        // Include a contradictory pair `(>= x 20)` (unit false core!) + needed atoms
        g.add_rule(nb, GrammarRule::make_constant(mk_bin(th, smtlib::GEQ, x, th.numeral("20"))));
        g.add_rule(nb, GrammarRule::make_constant(mk_bin(th, smtlib::LEQ, y, th.numeral("0"))));
        g.add_rule(nb, GrammarRule::make_constant(mk_bin(th, smtlib::GEQ, x, th.numeral("1"))));
        g.add_rule(nb, GrammarRule::make_constant(mk_bin(th, smtlib::GEQ, y, th.numeral("1"))));

        SygusAbductOptions opts;
        opts.check_abducts = true;
        opts.filter_mode = SygusFilterSolMode::STRONG;
        SygusAbductSolver solver(th, opts);

        AbductResult r = solver.get_abduct("A_conj", axioms, goal, &g);
        ABD_CHECK(r.status == LBool::SAT && r.abduct != nullptr);
        ABD_CHECK(solver.stats().used_core_connective);
        ABD_CHECK(SygusAbductSolver::check_abduct(th, axioms, goal, r.abduct));
    }

    // 2d. LRA abduction
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        Term* rx = th.term(th.declare_fun("rx", {}, th.real_sort()));
        Term* ry = th.term(th.declare_fun("ry", {}, th.real_sort()));

        std::vector<Term*> axioms = {
            mk_bin(th, smtlib::GEQ, rx, th.constant(Rational::value_of(1, 2), th.real_sort()))
        };
        Term* goal = mk_bin(th, smtlib::GEQ, mk_bin(th, smtlib::PLUS, rx, ry),
                            th.constant(Rational::value_of(1, 1), th.real_sort()));

        SygusAbductOptions opts;
        opts.check_abducts = true;
        SygusAbductSolver solver(th, opts);
        AbductResult r = solver.get_abduct("A_real", axioms, goal);
        ABD_CHECK(r.status == LBool::SAT && r.abduct != nullptr);
        ABD_CHECK(SygusAbductSolver::check_abduct(th, axioms, goal, r.abduct));
    }

    std::cout << "[PASS] test_lia_and_lra_abduction\n";
    ++g_passed;
}

// ---------------------------------------------------------------------------
// 3. Restricted user grammar WITHOUT `and` + STRONG vs WEAK strength filtering
//    (modeled on the j >= 0 vs j >= 2 non-spurious-solution benchmark)
// ---------------------------------------------------------------------------
static void test_restricted_grammar_no_and_and_strength_filter() {
    Theory th;
    th.set_logic(Logics::all_logic());
    Term* n = th.term(th.declare_fun("n", {}, th.int_sort()));
    Term* m = th.term(th.declare_fun("m", {}, th.int_sort()));
    Term* i = th.term(th.declare_fun("i", {}, th.int_sort()));
    Term* j = th.term(th.declare_fun("j", {}, th.int_sort()));

    std::vector<Term*> axioms = {
        mk_bin(th, smtlib::GEQ, n, th.numeral("0")),
        mk_bin(th, smtlib::GEQ, m, th.numeral("0")),
        mk_bin(th, smtlib::LT, n, i),
        mk_bin(th, smtlib::LT, mk_bin(th, smtlib::PLUS, i, j), m),
    };
    Term* goal = mk_bin(th, smtlib::LEQ, n, m);

    // Restricted user grammar with NO `and`: GA -> (>= GI GI)
    SygusGrammar g;
    NtId ga = g.add_nonterminal("GA", th.bool_sort());
    NtId gi = g.add_nonterminal("GI", th.int_sort());
    g.start_nt = ga;
    g.add_rule(ga, GrammarRule::make_op(smtlib::GEQ, {gi, gi}));
    g.add_rule(gi, GrammarRule::make_var(i));
    g.add_rule(gi, GrammarRule::make_var(j));
    g.add_rule(gi, GrammarRule::make_constant(th.numeral("0")));
    g.add_rule(gi, GrammarRule::make_constant(th.numeral("1")));
    g.add_rule(gi, GrammarRule::make_op(smtlib::PLUS, {gi, gi}));
    g.add_rule(gi, GrammarRule::make_op(smtlib::MINUS, {gi}));

    SygusAbductOptions opts;
    opts.check_abducts = true;
    opts.filter_mode = SygusFilterSolMode::STRONG;
    opts.max_size = 5;
    opts.max_candidates = 600;

    SygusAbductSolver solver(th, opts);
    AbductResult r1 = solver.get_abduct("A_no_and", axioms, goal, &g);
    ABD_CHECK(r1.status == LBool::SAT && r1.abduct != nullptr);
    ABD_CHECK(!solver.stats().used_core_connective); // Fallback to direct CEGIS!
    ABD_CHECK(SygusAbductSolver::check_abduct(th, axioms, goal, r1.abduct));
    // Strict grammar conformance: solution MUST syntactically use `>=` and NEVER `<=` or `*`!
    ABD_CHECK(contains_op(r1.abduct, smtlib::GEQ));
    ABD_CHECK(!contains_op(r1.abduct, smtlib::LEQ));
    ABD_CHECK(!contains_op(r1.abduct, "*"));

    // 3b. Restricted WITH-`and` grammar: `Start -> (and Start Start) | (>= I I)`,
    //     `I -> x | y | 0 | 1 | (+ I I)` (forbids `<=` and `*`).
    //     Verifies CegisCoreConnective preserves raw grammar syntax (e.g. `>=` and `(+ x x)`,
    //     NOT rewritten to `<=` or `(* 2 x)`!).
    {
        Theory th2;
        th2.set_logic(Logics::all_logic());
        Term* x2 = th2.term(th2.declare_fun("x", {}, th2.int_sort()));
        Term* y2 = th2.term(th2.declare_fun("y", {}, th2.int_sort()));

        std::vector<Term*> ax2 = {};
        Term* g2 = mk_bin(th2, smtlib::AND,
                          mk_bin(th2, smtlib::GEQ, mk_bin(th2, smtlib::PLUS, x2, x2), th2.numeral("2")),
                          mk_bin(th2, smtlib::GEQ, y2, th2.numeral("1")));

        SygusGrammar g_and;
        NtId st = g_and.add_nonterminal("Start", th2.bool_sort());
        NtId ni = g_and.add_nonterminal("I", th2.int_sort());
        g_and.start_nt = st;
        g_and.add_rule(st, GrammarRule::make_op(smtlib::AND, {st, st}));
        g_and.add_rule(st, GrammarRule::make_op(smtlib::GEQ, {ni, ni}));
        g_and.add_rule(ni, GrammarRule::make_var(x2));
        g_and.add_rule(ni, GrammarRule::make_var(y2));
        g_and.add_rule(ni, GrammarRule::make_constant(th2.numeral("0")));
        g_and.add_rule(ni, GrammarRule::make_constant(th2.numeral("1")));
        g_and.add_rule(ni, GrammarRule::make_op(smtlib::PLUS, {ni, ni}));

        SygusAbductOptions opts2;
        opts2.check_abducts = true;
        opts2.filter_mode = SygusFilterSolMode::STRONG;
        SygusAbductSolver solver2(th2, opts2);

        AbductResult r2 = solver2.get_abduct("A_with_and_geq", ax2, g2, &g_and);
        ABD_CHECK(r2.status == LBool::SAT && r2.abduct != nullptr);
        ABD_CHECK(solver2.stats().used_core_connective);
        ABD_CHECK(SygusAbductSolver::check_abduct(th2, ax2, g2, r2.abduct));
        ABD_CHECK(contains_op(r2.abduct, smtlib::GEQ));
        ABD_CHECK(!contains_op(r2.abduct, smtlib::LEQ));
        ABD_CHECK(!contains_op(r2.abduct, "*"));
    }

    // Verify STRONG filter rejects `(>= j 2)` once `(>= j 0)` is accepted!
    {
        SolutionFilterStrength sf_strong(th, SygusFilterSolMode::STRONG, axioms);
        Term* j_ge_0 = mk_bin(th, smtlib::GEQ, j, th.numeral("0"));
        Term* j_ge_2 = mk_bin(th, smtlib::GEQ, j, th.numeral("2"));
        Term* j_ge_m1 = mk_bin(th, smtlib::GEQ, j, mk_un(th, smtlib::MINUS, th.numeral("1")));
        sf_strong.add_solution(j_ge_0);
        ABD_CHECK(!sf_strong.should_accept(j_ge_2));  // Stronger -> rejected!
        ABD_CHECK(sf_strong.should_accept(j_ge_m1));  // Weaker -> accepted!

        SolutionFilterStrength sf_weak(th, SygusFilterSolMode::WEAK, axioms);
        sf_weak.add_solution(j_ge_0);
        ABD_CHECK(sf_weak.should_accept(j_ge_2));     // Stronger -> accepted by WEAK filter!
        ABD_CHECK(!sf_weak.should_accept(j_ge_m1));   // Weaker -> rejected by WEAK filter!
    }

    std::cout << "[PASS] test_restricted_grammar_no_and_and_strength_filter\n";
    ++g_passed;
}

// ---------------------------------------------------------------------------
// 4. Multi-theory abduction: BV, String, Datatype, and UF (0-ary + k-ary)
// ---------------------------------------------------------------------------
static void test_bv_string_dt_uf_abduction() {
    // 4a. BitVec abduction
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        Sort* bv8 = th.get_bitvec_sort(8);
        Term* x = th.term(th.declare_fun("x", {}, bv8));
        Term* y = th.term(th.declare_fun("y", {}, bv8));
        Term* c1 = th.bitvec_const(BigInt(1), 8);

        std::vector<Term*> axioms = {mk_bin(th, smtlib::BVUGT, x, c1)};
        Term* goal = mk_bin(th, smtlib::BVUGT, y, c1);

        SygusAbductOptions opts;
        opts.check_abducts = true;
        SygusAbductSolver solver(th, opts);
        AbductResult r = solver.get_abduct("A_bv", axioms, goal);
        ABD_CHECK(r.status == LBool::SAT && r.abduct != nullptr);
        ABD_CHECK(SygusAbductSolver::check_abduct(th, axioms, goal, r.abduct));
    }

    // 4b. String abduction (including already-implied goal & non-trivial string equality)
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        Sort* str_s = th.get_string_sort();
        Term* s = th.term(th.declare_fun("s", {}, str_s));
        Term* t = th.term(th.declare_fun("t", {}, str_s));

        // Non-trivial string abduction: axiom len(s) >= 2, goal (= (str.++ s t) (str.++ s "a"))
        std::vector<Term*> axioms = {
            mk_bin(th, smtlib::GEQ, mk_un(th, smtlib::STR_LEN, s), th.numeral("2"))
        };
        Term* goal = th.mk_eq(mk_bin(th, smtlib::STR_CONCAT, s, t),
                              mk_bin(th, smtlib::STR_CONCAT, s, th.string_lit("a")));

        SygusAbductOptions opts;
        opts.check_abducts = true;
        SygusAbductSolver solver(th, opts);
        AbductResult r = solver.get_abduct("A_str", axioms, goal);
        ABD_CHECK(r.status == LBool::SAT && r.abduct != nullptr);
        ABD_CHECK(SygusAbductSolver::check_abduct(th, axioms, goal, r.abduct));

        // String abduction where axioms already entail goal (like streq benchmark)
        std::vector<Term*> axioms2 = {th.mk_eq(s, th.string_lit("Hello"))};
        Term* goal2 = th.mk_not(th.mk_eq(s, th.string_lit("hello")));
        AbductResult r2 = solver.get_abduct("A_str2", axioms2, goal2);
        ABD_CHECK(r2.status == LBool::SAT && r2.abduct != nullptr);
        ABD_CHECK(SygusAbductSolver::check_abduct(th, axioms2, goal2, r2.abduct));

        // Exact QF_SLIA regression: (declare-const s String) (get-abduct A (= (str.++ s "a") "ba"))
        // Must return a valid, consistent, entailing abduct with BOTH check_abducts=false and true!
        {
            Theory th_s;
            th_s.set_logic(Logics::value_of("QF_SLIA"));
            Term* s1 = th_s.term(th_s.declare_fun("s", {}, th_s.get_string_sort()));
            Term* g_ba = th_s.mk_eq(mk_bin(th_s, smtlib::STR_CONCAT, s1, th_s.string_lit("a")),
                                    th_s.string_lit("ba"));

            // With check_abducts = false (must STILL never emit unsound `(str.suffixof "ba" s)`!)
            SygusAbductOptions opts_nc;
            opts_nc.check_abducts = false;
            SygusAbductSolver solv_nc(th_s, opts_nc);
            AbductResult r_nc = solv_nc.get_abduct("A_ba_nc", {}, g_ba);
            ABD_CHECK(r_nc.status == LBool::SAT && r_nc.abduct != nullptr);
            ABD_CHECK(SygusAbductSolver::check_abduct(th_s, {}, g_ba, r_nc.abduct));

            // With check_abducts = true
            SygusAbductOptions opts_chk;
            opts_chk.check_abducts = true;
            SygusAbductSolver solv_chk(th_s, opts_chk);
            AbductResult r_chk = solv_chk.get_abduct("A_ba_chk", {}, g_ba);
            ABD_CHECK(r_chk.status == LBool::SAT && r_chk.abduct != nullptr);
            ABD_CHECK(SygusAbductSolver::check_abduct(th_s, {}, g_ba, r_chk.abduct));
        }

        // Multi-candidate QF_SLIA get-abduct-next (with check_abducts = false, independently verified)
        {
            // STRONG mode on disjunctive string goal: multiple non-stronger abducts!
            Theory th_s2;
            th_s2.set_logic(Logics::value_of("QF_SLIA"));
            Term* s2 = th_s2.term(th_s2.declare_fun("s", {}, th_s2.get_string_sort()));
            Term* g_disj = th_s2.mk_or(
                mk_bin(th_s2, smtlib::STR_PREFIXOF, th_s2.string_lit("a"), s2),
                mk_bin(th_s2, smtlib::STR_SUFFIXOF, th_s2.string_lit("b"), s2));

            SygusAbductOptions opts_strong;
            opts_strong.check_abducts = false;
            opts_strong.filter_mode = SygusFilterSolMode::STRONG;
            SygusAbductSolver solv_strong(th_s2, opts_strong);
            SolutionFilterStrength sf_strong(th_s2, SygusFilterSolMode::STRONG, {});

            std::vector<Term*> sols_strong;
            AbductResult rn = solv_strong.get_abduct("A_str_strong", {}, g_disj);
            for (int k = 0; k < 3 && rn.status == LBool::SAT; ++k) {
                ABD_CHECK(rn.abduct != nullptr);
                ABD_CHECK(SygusAbductSolver::check_abduct(th_s2, {}, g_disj, rn.abduct));
                ABD_CHECK(sf_strong.should_accept(rn.abduct));
                sf_strong.add_solution(rn.abduct);
                sols_strong.push_back(rn.abduct);
                if (k < 2) rn = solv_strong.get_abduct_next();
            }
            ABD_CHECK(sols_strong.size() >= 2);

            // NONE mode on `(str.contains s "a")`: multiple semantically distinct valid abducts!
            Term* g_ctn = mk_bin(th_s2, smtlib::STR_CONTAINS, s2, th_s2.string_lit("a"));
            SygusAbductOptions opts_none;
            opts_none.check_abducts = false;
            opts_none.filter_mode = SygusFilterSolMode::NONE;
            SygusAbductSolver solv_none(th_s2, opts_none);
            SolutionFilterStrength sf_none(th_s2, SygusFilterSolMode::NONE, {});

            std::vector<Term*> sols_none;
            AbductResult r_none = solv_none.get_abduct("A_str_none", {}, g_ctn);
            for (int k = 0; k < 3 && r_none.status == LBool::SAT; ++k) {
                ABD_CHECK(r_none.abduct != nullptr);
                ABD_CHECK(SygusAbductSolver::check_abduct(th_s2, {}, g_ctn, r_none.abduct));
                ABD_CHECK(sf_none.should_accept(r_none.abduct));
                sf_none.add_solution(r_none.abduct);
                sols_none.push_back(r_none.abduct);
                if (k < 2) r_none = solv_none.get_abduct_next();
            }
            ABD_CHECK(sols_none.size() == 3);
        }
    }

    // 4c. Datatype abduction (List: `(distinct x nil)` entails `(= x (cons (head x) (tail x)))`,
    //     and non-trivial DT abduction where axiom is true and goal is `((_ is cons) x)`)
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        SortSymbol* list_sym = th.declare_datatype_symbol("List", 0);
        Sort* list_sort = th.get_sort("List");
        std::vector<DataTypeConstructor> ctors;
        {
            DataTypeConstructor c0;
            c0.name = th.intern_string("nil");
            ctors.push_back(std::move(c0));
            DataTypeConstructor c1;
            c1.name = th.intern_string("cons");
            c1.selectors = {th.intern_string("head"), th.intern_string("tail")};
            c1.selector_sorts = {th.int_sort(), list_sort};
            ctors.push_back(std::move(c1));
        }
        th.register_datatype_constructors(list_sym, {}, std::move(ctors));

        Term* x = th.term(th.declare_fun("x", {}, list_sort));
        Term* nil_t = th.term("nil");
        Term* hd_x = mk_un(th, "head", x);
        Term* tl_x = mk_un(th, "tail", x);
        Term* cons_x = mk_bin(th, "cons", hd_x, tl_x);

        SygusAbductOptions opts;
        opts.check_abducts = true;
        SygusAbductSolver solver(th, opts);

        // Case 1: `(distinct x nil)` already implies `(= x (cons (head x) (tail x)))`
        std::vector<Term*> ax1 = {th.mk_not(th.mk_eq(x, nil_t))};
        Term* g1 = th.mk_eq(x, cons_x);
        AbductResult r1 = solver.get_abduct("A_dt1", ax1, g1);
        ABD_CHECK(r1.status == LBool::SAT && r1.abduct != nullptr);
        ABD_CHECK(SygusAbductSolver::check_abduct(th, ax1, g1, r1.abduct));

        // Case 2: Non-trivial DT abduction (no axioms, goal `(= x (cons (head x) (tail x)))`)
        std::vector<Term*> ax2 = {};
        AbductResult r2 = solver.get_abduct("A_dt2", ax2, g1);
        ABD_CHECK(r2.status == LBool::SAT && r2.abduct != nullptr);
        ABD_CHECK(SygusAbductSolver::check_abduct(th, ax2, g1, r2.abduct));
    }

    // 4d. UF abduction (both k-ary UF `(p 0)` and UF congruence `(= (f a) (f b))`)
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        Sort* i1[1] = {th.int_sort()};
        FunctionSymbol* p = th.declare_fun("p", i1, th.bool_sort());
        FunctionSymbol* f = th.declare_fun("f", i1, th.int_sort());
        Term* a = th.term(th.declare_fun("a", {}, th.int_sort()));
        Term* b = th.term(th.declare_fun("b", {}, th.int_sort()));

        SygusAbductOptions opts;
        opts.check_abducts = true;
        SygusAbductSolver solver(th, opts);

        // Case 1: `(p 0)` already asserted
        Term* p0 = th.term(p, th.numeral("0"));
        std::vector<Term*> ax1 = {p0};
        AbductResult r1 = solver.get_abduct("A_uf1", ax1, p0);
        ABD_CHECK(r1.status == LBool::SAT && r1.abduct != nullptr);
        ABD_CHECK(SygusAbductSolver::check_abduct(th, ax1, p0, r1.abduct));

        // Case 2: UF congruence abduction (axiom `(= (f a) 5)`, goal `(= (f b) 5)` -> `(= a b)`!)
        std::vector<Term*> ax2 = {th.mk_eq(th.term(f, a), th.numeral("5"))};
        Term* g2 = th.mk_eq(th.term(f, b), th.numeral("5"));
        AbductResult r2 = solver.get_abduct("A_uf2", ax2, g2);
        ABD_CHECK(r2.status == LBool::SAT && r2.abduct != nullptr);
        ABD_CHECK(SygusAbductSolver::check_abduct(th, ax2, g2, r2.abduct));
    }

    std::cout << "[PASS] test_bv_string_dt_uf_abduction\n";
    ++g_passed;
}

// ---------------------------------------------------------------------------
// 5. Inconsistent axioms, impossible goal, non-productive grammar, and
//    unsatisfiable restricted grammar -> all return non-SAT cleanly!
// ---------------------------------------------------------------------------
static void test_infeasible_and_edge_cases() {
    Theory th;
    th.set_logic(Logics::all_logic());
    Term* x = th.term(th.declare_fun("x", {}, th.int_sort()));
    Term* y = th.term(th.declare_fun("y", {}, th.int_sort()));

    SygusAbductOptions opts;
    opts.check_abducts = true;
    SygusAbductSolver solver(th, opts);

    // 5a. Inconsistent axioms (`x > 5 /\ x < 2`) -> UNSAT (fail)
    {
        std::vector<Term*> axioms = {
            mk_bin(th, smtlib::GT, x, th.numeral("5")),
            mk_bin(th, smtlib::LT, x, th.numeral("2")),
        };
        AbductResult r = solver.get_abduct("A_incons", axioms, mk_bin(th, smtlib::GT, x, y));
        ABD_CHECK(r.status == LBool::UNSAT && r.abduct == nullptr);
    }

    // 5b. Impossible goal (`false`) -> UNSAT (fail)
    {
        std::vector<Term*> axioms = {mk_bin(th, smtlib::GEQ, x, th.numeral("0"))};
        AbductResult r = solver.get_abduct("A_false", axioms, th.false_term());
        ABD_CHECK(r.status == LBool::UNSAT && r.abduct == nullptr);
    }

    // 5c. Non-productive grammar -> UNSAT (fail) cleanly without hanging
    {
        SygusGrammar empty_g;
        NtId s = empty_g.add_nonterminal("Start", th.bool_sort());
        empty_g.start_nt = s;
        empty_g.add_rule(s, GrammarRule::make_op(smtlib::NOT, {s})); // No base case!

        std::vector<Term*> axioms = {mk_bin(th, smtlib::GEQ, x, th.numeral("0"))};
        AbductResult r = solver.get_abduct("A_nonprod", axioms, mk_bin(th, smtlib::GT, x, th.numeral("5")), &empty_g);
        ABD_CHECK(r.status == LBool::UNSAT && r.abduct == nullptr);
    }

    // 5d. Finite restricted grammar with NO valid abduct -> UNSAT (fail)
    {
        SygusGrammar fin_g;
        NtId s = fin_g.add_nonterminal("Start", th.bool_sort());
        fin_g.start_nt = s;
        fin_g.add_rule(s, GrammarRule::make_constant(mk_bin(th, smtlib::LT, x, th.numeral("0"))));
        fin_g.add_rule(s, GrammarRule::make_constant(mk_bin(th, smtlib::EQUALS, y, th.numeral("1"))));

        std::vector<Term*> axioms = {mk_bin(th, smtlib::GEQ, x, th.numeral("0"))};
        Term* goal = mk_bin(th, smtlib::GT, x, th.numeral("10"));
        AbductResult r = solver.get_abduct("A_no_sol", axioms, goal, &fin_g);
        ABD_CHECK(r.status == LBool::UNSAT && r.abduct == nullptr);
    }

    // 5e. Independent check_abduct rejects invalid abducts (inconsistent or non-entailing)
    {
        std::vector<Term*> axioms = {mk_bin(th, smtlib::GEQ, x, th.numeral("0"))};
        Term* goal = mk_bin(th, smtlib::GT, x, th.numeral("5"));
        // Inconsistent abduct `(< x 0)`
        ABD_CHECK(!SygusAbductSolver::check_abduct(th, axioms, goal, mk_bin(th, smtlib::LT, x, th.numeral("0"))));
        // Too-weak abduct `(>= x 1)` (does not entail `x > 5`)
        ABD_CHECK(!SygusAbductSolver::check_abduct(th, axioms, goal, mk_bin(th, smtlib::GEQ, x, th.numeral("1"))));
        // Valid abduct `(>= x 6)`
        ABD_CHECK(SygusAbductSolver::check_abduct(th, axioms, goal, mk_bin(th, smtlib::GEQ, x, th.numeral("6"))));
    }

    std::cout << "[PASS] test_infeasible_and_edge_cases\n";
    ++g_passed;
}

// ---------------------------------------------------------------------------
// 6. Variant #2 non-unit false-core backtracking & antecedent support
// ---------------------------------------------------------------------------
static void test_core_connective_false_core_and_antecedent() {
    // 6a. Pairwise false core `{a, b}` where `S /\ a` is SAT and `S /\ b` is SAT,
    //     but `S /\ a /\ b` is UNSAT. General Path B must learn the 2-atom false core
    //     and backtrack to the consistent conjunction `(>= x 10) /\ (>= y 10)`.
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        Term* x = th.term(th.declare_fun("x", {}, th.int_sort()));
        Term* y = th.term(th.declare_fun("y", {}, th.int_sort()));

        std::vector<Term*> side = {};
        Term* goal = mk_bin(th, smtlib::AND,
                            mk_bin(th, smtlib::GEQ, x, th.numeral("8")),
                            mk_bin(th, smtlib::GEQ, y, th.numeral("8")));

        SygusGrammar g;
        NtId s = g.add_nonterminal("Start", th.bool_sort());
        g.start_nt = s;
        g.add_rule(s, GrammarRule::make_op(smtlib::AND, {s, s}));
        // Two mutually contradictory atoms (neither is a unit false core, neither is `(not ...)`):
        g.add_rule(s, GrammarRule::make_constant(mk_bin(th, smtlib::LEQ, x, th.numeral("3"))));
        g.add_rule(s, GrammarRule::make_constant(mk_bin(th, smtlib::GEQ, x, th.numeral("5"))));
        // Valid consistent atoms needed to entail goal:
        g.add_rule(s, GrammarRule::make_constant(mk_bin(th, smtlib::GEQ, x, th.numeral("10"))));
        g.add_rule(s, GrammarRule::make_constant(mk_bin(th, smtlib::GEQ, y, th.numeral("10"))));

        std::vector<Term*> syms = {x, y};
        auto fps = g.generalize_from_symbols(th, syms);
        std::unordered_map<TermVariable*, Term*> p2o;
        for (size_t i = 0; i < fps.size(); ++i) p2o[fps[i]] = syms[i];

        CoreConnectiveOptions copts;
        copts.allow_empty_conj = false;
        copts.prune_supersets_of_blocked = false; // Force General Path B without witness model
        copts.use_core_minimize = true;
        CegisCoreConnective cc(th, copts);
        cc.init(g, p2o, side, goal);

        auto [st, sol] = cc.next_solution();
        ABD_CHECK(st == LBool::SAT && sol != nullptr);
        ABD_CHECK(cc.stats().false_cores_learned >= 1);
        ABD_CHECK(SygusAbductSolver::check_abduct(th, side, goal, sol));
    }

    // 6b. Non-null antecedent: `side /\ antecedent /\ C => target` while `side /\ C` is SAT.
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        Term* x = th.term(th.declare_fun("x", {}, th.int_sort()));
        Term* y = th.term(th.declare_fun("y", {}, th.int_sort()));

        std::vector<Term*> side = {mk_bin(th, smtlib::GEQ, x, th.numeral("0"))};
        Term* antecedent = mk_bin(th, smtlib::GEQ, y, th.numeral("5"));
        Term* target = mk_bin(th, smtlib::GEQ, mk_bin(th, smtlib::PLUS, x, y), th.numeral("10"));

        SygusGrammar g;
        NtId s = g.add_nonterminal("Start", th.bool_sort());
        g.start_nt = s;
        g.add_rule(s, GrammarRule::make_op(smtlib::AND, {s, s}));
        g.add_rule(s, GrammarRule::make_constant(mk_bin(th, smtlib::GEQ, x, th.numeral("5"))));
        g.add_rule(s, GrammarRule::make_constant(mk_bin(th, smtlib::LT, x, th.numeral("0"))));

        std::vector<Term*> syms = {x, y};
        auto fps = g.generalize_from_symbols(th, syms);
        std::unordered_map<TermVariable*, Term*> p2o;
        for (size_t i = 0; i < fps.size(); ++i) p2o[fps[i]] = syms[i];

        CoreConnectiveOptions copts;
        copts.allow_empty_conj = false;
        CegisCoreConnective cc(th, copts);
        cc.init(g, p2o, side, target, antecedent);

        auto [st, sol] = cc.next_solution();
        ABD_CHECK(st == LBool::SAT && sol != nullptr);
        // Check `side /\ sol` is SAT and `side /\ antecedent /\ sol /\ ~target` is UNSAT.
        std::vector<Term*> with_ant = side;
        with_ant.push_back(antecedent);
        ABD_CHECK(SygusAbductSolver::check_abduct(th, with_ant, target, sol));
    }

    // 6c. Large finite pool (`pool_.size() > enrich_cap (24)`) where enumerator exhausts
    //     and the ONLY valid atom sits at index 0 (outside initial newest-first 24-atom window).
    //     Recording a new CE point MUST trigger progress so Phase 1 selects atom 0!
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        Term* x = th.term(th.declare_fun("x", {}, th.int_sort()));
        Term* y = th.term(th.declare_fun("y", {}, th.int_sort()));

        std::vector<Term*> side = {};
        Term* goal = mk_bin(th, smtlib::GEQ, x, th.numeral("100"));

        SygusGrammar g;
        NtId s = g.add_nonterminal("Start", th.bool_sort());
        g.start_nt = s;
        g.add_rule(s, GrammarRule::make_op(smtlib::AND, {s, s}));
        // Atom 0: the ONLY valid abduct!
        g.add_rule(s, GrammarRule::make_constant(mk_bin(th, smtlib::GEQ, x, th.numeral("100"))));
        // 30 decoy atoms on `y` (mutually consistent, none entails `x >= 100`), exceeding enrich_cap=24.
        for (int k = 1; k <= 30; ++k) {
            g.add_rule(s, GrammarRule::make_constant(
                              mk_bin(th, smtlib::GEQ, y, th.numeral(std::to_string(k)))));
        }

        std::vector<Term*> syms = {x, y};
        auto fps = g.generalize_from_symbols(th, syms);
        std::unordered_map<TermVariable*, Term*> p2o;
        for (size_t i = 0; i < fps.size(); ++i) p2o[fps[i]] = syms[i];

        CoreConnectiveOptions copts;
        copts.allow_empty_conj = false;
        copts.prune_supersets_of_blocked = false; // Force General Path B
        copts.max_batch_assumptions = 8;          // Strictly smaller than kEnumBatch (16) & pool (31)
        copts.preserve_syntax = true;
        CegisCoreConnective cc(th, copts);
        cc.init(g, p2o, side, goal);

        auto [st, sol] = cc.next_solution();
        ABD_CHECK(st == LBool::SAT && sol != nullptr);
        ABD_CHECK(cc.stats().ce_points_added >= 1);
        ABD_CHECK(SygusAbductSolver::check_abduct(th, side, goal, sol));
    }

    // 6d. Antecedent + STRONG (`prune_supersets_of_blocked = true`) must NOT falsely exhaust
    //     when `S /\ ant /\ target /\ ~sol_1` is UNSAT, because `S /\ sol_2 /\ ~sol_1` can still
    //     be SAT on models where `~ant` holds!
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        Term* x = th.term(th.declare_fun("x", {}, th.int_sort()));

        std::vector<Term*> side = {};
        Term* antecedent = th.mk_eq(x, th.numeral("5"));
        Term* target = mk_bin(th, smtlib::GEQ, x, th.numeral("5"));
        Term* atom1 = th.mk_eq(x, th.numeral("5"));
        Term* atom2 = mk_bin(th, smtlib::GEQ, x, th.numeral("0"));

        SygusGrammar g;
        NtId s = g.add_nonterminal("Start", th.bool_sort());
        g.start_nt = s;
        g.add_rule(s, GrammarRule::make_op(smtlib::AND, {s, s}));
        g.add_rule(s, GrammarRule::make_constant(atom1));
        g.add_rule(s, GrammarRule::make_constant(atom2));

        std::vector<Term*> syms = {x};
        auto fps = g.generalize_from_symbols(th, syms);
        std::unordered_map<TermVariable*, Term*> p2o;
        for (size_t i = 0; i < fps.size(); ++i) p2o[fps[i]] = syms[i];

        CoreConnectiveOptions copts;
        copts.allow_empty_conj = false;
        copts.prune_supersets_of_blocked = true;
        copts.preserve_syntax = true;
        CegisCoreConnective cc(th, copts);
        cc.init(g, p2o, side, target, antecedent);

        // Pre-block `(= x 5)`: now `side /\ antecedent /\ target /\ ~(= x 5)` IS UNSAT,
        // yet `(>= x 0)` is STILL a valid non-stronger solution wrt `side`!
        SolutionFilterStrength filter(th, SygusFilterSolMode::STRONG, side);
        filter.add_solution(atom1);
        cc.add_blocked_solution_formula(atom1);
        cc.set_accept_filter([&](Term* cand) { return filter.should_accept(cand); });

        auto [st, sol] = cc.next_solution();
        ABD_CHECK(st == LBool::SAT && sol != nullptr);
        ABD_CHECK(sol == atom2);
        std::vector<Term*> with_ant = {antecedent};
        ABD_CHECK(SygusAbductSolver::check_abduct(th, with_ant, target, sol));
    }

    std::cout << "[PASS] test_core_connective_false_core_and_antecedent\n";
    ++g_passed;
}

// ---------------------------------------------------------------------------
// 7. End-to-end get-abduct-next under STRONG / WEAK / NONE, non-recursive
//    `and` grammar fallback, and Array abduction
// ---------------------------------------------------------------------------
static void test_filter_modes_nonrecursive_and_arrays() {
    // 7a. STRONG vs WEAK vs NONE end-to-end get-abduct-next on a finite lattice of atoms
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        Term* x = th.term(th.declare_fun("x", {}, th.int_sort()));
        Term* y = th.term(th.declare_fun("y", {}, th.int_sort()));

        std::vector<Term*> axioms = {mk_bin(th, smtlib::GEQ, y, th.numeral("0"))};
        Term* goal = mk_bin(th, smtlib::GEQ, x, th.numeral("5"));

        // Grammar with a chain of valid abducts: x >= 10 => x >= 7 => x >= 5, plus y >= 1
        SygusGrammar g;
        NtId s = g.add_nonterminal("Start", th.bool_sort());
        g.start_nt = s;
        g.add_rule(s, GrammarRule::make_op(smtlib::AND, {s, s}));
        g.add_rule(s, GrammarRule::make_constant(mk_bin(th, smtlib::GEQ, x, th.numeral("10"))));
        g.add_rule(s, GrammarRule::make_constant(mk_bin(th, smtlib::GEQ, x, th.numeral("7"))));
        g.add_rule(s, GrammarRule::make_constant(mk_bin(th, smtlib::GEQ, x, th.numeral("5"))));
        g.add_rule(s, GrammarRule::make_constant(mk_bin(th, smtlib::GEQ, y, th.numeral("1"))));

        // STRONG mode: every new solution must be non-stronger than prior disjunction,
        // and once `x >= 5` (equivalent to goal) is reached, next call MUST return UNSAT!
        {
            SygusAbductOptions opts;
            opts.check_abducts = true;
            opts.filter_mode = SygusFilterSolMode::STRONG;
            SygusAbductSolver solver(th, opts);
            SolutionFilterStrength verifier(th, SygusFilterSolMode::STRONG, axioms);

            std::vector<Term*> sols;
            AbductResult r = solver.get_abduct("A_strong", axioms, goal, &g);
            while (r.status == LBool::SAT && sols.size() < 10) {
                ABD_CHECK(r.abduct != nullptr);
                ABD_CHECK(SygusAbductSolver::check_abduct(th, axioms, goal, r.abduct));
                ABD_CHECK(verifier.should_accept(r.abduct));
                verifier.add_solution(r.abduct);
                sols.push_back(r.abduct);
                r = solver.get_abduct_next();
            }
            ABD_CHECK(!sols.empty());
            ABD_CHECK(r.status == LBool::UNSAT); // Exact completion via witness_ctx_!
        }

        // WEAK mode: produces multiple non-weaker abducts (e.g. strengthenings with `y >= 1`).
        {
            SygusAbductOptions opts;
            opts.check_abducts = true;
            opts.filter_mode = SygusFilterSolMode::WEAK;
            SygusAbductSolver solver(th, opts);
            SolutionFilterStrength verifier(th, SygusFilterSolMode::WEAK, axioms);

            std::vector<Term*> sols;
            AbductResult r = solver.get_abduct("A_weak", axioms, goal, &g);
            for (int k = 0; k < 2 && r.status == LBool::SAT; ++k) {
                ABD_CHECK(r.abduct != nullptr);
                ABD_CHECK(SygusAbductSolver::check_abduct(th, axioms, goal, r.abduct));
                ABD_CHECK(verifier.should_accept(r.abduct));
                verifier.add_solution(r.abduct);
                sols.push_back(r.abduct);
                if (k < 1) r = solver.get_abduct_next();
            }
            ABD_CHECK(sols.size() == 2);
        }

        // NONE mode: produces multiple semantically distinct abducts.
        {
            SygusAbductOptions opts;
            opts.check_abducts = true;
            opts.filter_mode = SygusFilterSolMode::NONE;
            SygusAbductSolver solver(th, opts);
            SolutionFilterStrength verifier(th, SygusFilterSolMode::NONE, axioms);

            std::vector<Term*> sols;
            AbductResult r = solver.get_abduct("A_none", axioms, goal, &g);
            for (int k = 0; k < 3 && r.status == LBool::SAT; ++k) {
                ABD_CHECK(r.abduct != nullptr);
                ABD_CHECK(SygusAbductSolver::check_abduct(th, axioms, goal, r.abduct));
                ABD_CHECK(verifier.should_accept(r.abduct));
                verifier.add_solution(r.abduct);
                sols.push_back(r.abduct);
                if (k < 2) r = solver.get_abduct_next();
            }
            ABD_CHECK(sols.size() == 3);
        }
    }

    // 7b. Non-recursive `Start -> (and A B)` grammar MUST fall back to direct CEGIS
    //     (not CegisCoreConnective) so solutions strictly respect `L(Start)`.
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        Term* x = th.term(th.declare_fun("x", {}, th.int_sort()));
        Term* y = th.term(th.declare_fun("y", {}, th.int_sort()));

        std::vector<Term*> axioms = {};
        Term* goal = mk_bin(th, smtlib::AND,
                            mk_bin(th, smtlib::GEQ, x, th.numeral("1")),
                            mk_bin(th, smtlib::GEQ, y, th.numeral("1")));

        SygusGrammar g;
        NtId st = g.add_nonterminal("Start", th.bool_sort());
        NtId na = g.add_nonterminal("A", th.bool_sort());
        NtId nb = g.add_nonterminal("B", th.bool_sort());
        g.start_nt = st;
        g.add_rule(st, GrammarRule::make_op(smtlib::AND, {na, nb}));
        g.add_rule(na, GrammarRule::make_constant(mk_bin(th, smtlib::GEQ, x, th.numeral("1"))));
        g.add_rule(na, GrammarRule::make_constant(mk_bin(th, smtlib::LEQ, x, th.numeral("0"))));
        g.add_rule(nb, GrammarRule::make_constant(mk_bin(th, smtlib::GEQ, y, th.numeral("1"))));
        g.add_rule(nb, GrammarRule::make_constant(mk_bin(th, smtlib::LEQ, y, th.numeral("0"))));

        SygusAbductOptions opts;
        opts.check_abducts = true;
        SygusAbductSolver solver(th, opts);
        AbductResult r = solver.get_abduct("A_nonrec", axioms, goal, &g);
        ABD_CHECK(r.status == LBool::SAT && r.abduct != nullptr);
        ABD_CHECK(!solver.stats().used_core_connective); // Non-recursive `and` -> direct CEGIS!
        ABD_CHECK(SygusAbductSolver::check_abduct(th, axioms, goal, r.abduct));
    }

    // 7c. Array theory abduction: axiom `(= (select a i) 42)`, goal `(= (select a j) 42)` -> `(= i j)`
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        Sort* arr_sort = th.get_array_sort(th.int_sort(), th.int_sort());
        Term* a = th.term(th.declare_fun("a", {}, arr_sort));
        Term* i = th.term(th.declare_fun("i", {}, th.int_sort()));
        Term* j = th.term(th.declare_fun("j", {}, th.int_sort()));

        std::vector<Term*> axioms = {
            th.mk_eq(mk_bin(th, smtlib::SELECT, a, i), th.numeral("42"))
        };
        Term* goal = th.mk_eq(mk_bin(th, smtlib::SELECT, a, j), th.numeral("42"));

        SygusAbductOptions opts;
        opts.check_abducts = true;
        SygusAbductSolver solver(th, opts);
        AbductResult r = solver.get_abduct("A_arr", axioms, goal);
        ABD_CHECK(r.status == LBool::SAT && r.abduct != nullptr);
        ABD_CHECK(SygusAbductSolver::check_abduct(th, axioms, goal, r.abduct));
    }

    std::cout << "[PASS] test_filter_modes_nonrecursive_and_arrays\n";
    ++g_passed;
}

int run_sygus_abduct_tests() {
    test_core_index_trie();
    test_lia_and_lra_abduction();
    test_restricted_grammar_no_and_and_strength_filter();
    test_bv_string_dt_uf_abduction();
    test_infeasible_and_edge_cases();
    test_core_connective_false_core_and_antecedent();
    test_filter_modes_nonrecursive_and_arrays();
    std::cout << "All " << g_passed << " sygus_abduct tests passed!\n";
    return 0;
}
