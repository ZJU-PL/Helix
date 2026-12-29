#include "test_helpers.hpp"

#include "logic/smtlib_constants.hpp"
#include "smtlib2/portfolio_driver.hpp"
#include "smtlib2/smtlib2_parser.hpp"
#include "tptp/tptp_driver.hpp"
#include "tptp/tptp_parser.hpp"

#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

using namespace helix;
using namespace helix::tptp;
using helix_test::SilentLogger;
using helix_test::trim;

namespace {

int g_passed = 0;

struct TptpRunOutput {
    TptpSolveResult result;
    std::string stdout_text;
};

TptpRunOutput run_tptp(const std::string& input,
                       const std::vector<std::pair<std::string, std::string>>& opts = {},
                       bool respect_user_side_engines = false,
                       const std::string& base_dir = "") {
    SilentLogger log;
    OptionMap options(log, false);
    for (const auto& [k, v] : opts) {
        options.set_from_string(k, v);
    }
    HelixSolver solver(options);
    std::ostringstream out;
    TptpDriverConfig cfg;
    cfg.respect_user_side_engines = respect_user_side_engines;
    TptpDriver driver(solver, options, out, cfg);
    TptpSolveResult res = driver.solve_string(input, "<test>", base_dir);
    return {std::move(res), out.str()};
}

TptpRunOutput run_tptp_cfg(const std::string& input,
                           TptpDriverConfig cfg,
                           const std::vector<std::pair<std::string, std::string>>& opts = {},
                           const std::string& source_name = "<test>",
                           const std::string& base_dir = "") {
    SilentLogger log;
    OptionMap options(log, false);
    for (const auto& [k, v] : opts) {
        options.set_from_string(k, v);
    }
    HelixSolver solver(options);
    std::ostringstream out;
    TptpDriver driver(solver, options, out, std::move(cfg));
    TptpSolveResult res = driver.solve_string(input, source_name, base_dir);
    CHECK(!solver.tptp_proof_trace()); // RAII guard always restores proof trace flag
    return {std::move(res), out.str()};
}

TptpRunOutput run_tptp_file(const std::string& path,
                            const std::vector<std::pair<std::string, std::string>>& opts = {}) {
    SilentLogger log;
    OptionMap options(log, false);
    for (const auto& [k, v] : opts) {
        options.set_from_string(k, v);
    }
    HelixSolver solver(options);
    std::ostringstream out;
    TptpDriver driver(solver, options, out);
    TptpSolveResult res = driver.solve_file(path);
    return {std::move(res), out.str()};
}

void write_text_file(const std::filesystem::path& p, const std::string& content) {
    std::filesystem::create_directories(p.parent_path());
    std::ofstream ofs(p, std::ios::binary);
    CHECK(ofs.is_open());
    ofs << content;
}

void test_cnf_refutation_and_sat() {
    // FO CNF refutation with implicit universal quantification and optional source annotations.
    const std::string unsat_cnf = R"(
        cnf(c1, axiom, p(X) | q(X), file('test.p', c1)).
        cnf(c2, axiom, ~p(f(Y)) | r(Y), inference(dummy, [status(thm)], [c1])).
        cnf(c3, axiom, ~q(f(a))).
        cnf(c4, negated_conjecture, ~r(a)).
    )";
    auto r1 = run_tptp(unsat_cnf);
    CHECK(r1.result.ok);
    CHECK(!r1.result.has_conjecture);
    CHECK(r1.result.szs == SzsStatus::Unsatisfiable);
    CHECK(trim(r1.stdout_text) == "% SZS status Unsatisfiable");

    // Equational CNF refutation with parenthesized literals and !=.
    const std::string eq_cnf = R"(
        cnf(e1, axiom, (f(X) = X)).
        cnf(e2, negated_conjecture, (f(a) != a)).
    )";
    auto r2 = run_tptp(eq_cnf);
    CHECK(r2.result.ok);
    CHECK(r2.result.szs == SzsStatus::Unsatisfiable);
    CHECK(trim(r2.stdout_text) == "% SZS status Unsatisfiable");

    // Satisfiable CNF (must report Satisfiable, NOT CounterSatisfiable even with negated_conjecture).
    const std::string sat_cnf = R"(
        cnf(s1, axiom, p(X) | q(X)).
        cnf(s2, negated_conjecture, ~p(a)).
    )";
    auto r3 = run_tptp(sat_cnf);
    CHECK(r3.result.ok);
    CHECK(!r3.result.has_conjecture);
    CHECK(r3.result.szs == SzsStatus::Satisfiable);
    CHECK(trim(r3.stdout_text) == "% SZS status Satisfiable");

    // Empty / $false / $true clauses.
    auto r4 = run_tptp("cnf(empty, plain, $false).\n");
    CHECK(r4.result.ok && r4.result.szs == SzsStatus::Unsatisfiable);

    auto r5 = run_tptp("cnf(triv, plain, $true).\n");
    CHECK(r5.result.ok && r5.result.szs == SzsStatus::Satisfiable);

    std::cout << "[PASS] test_cnf_refutation_and_sat\n";
    ++g_passed;
}

void test_fof_pelletier_theorems() {
    // Pelletier 18: ? [Y] : ! [X] : (f(Y) => f(X))
    auto p18 = run_tptp("fof(pel18, conjecture, ? [Y] : ! [X] : (f(Y) => f(X))).\n");
    CHECK(p18.result.ok);
    CHECK(p18.result.has_conjecture);
    CHECK(p18.result.szs == SzsStatus::Theorem);
    CHECK(trim(p18.stdout_text) == "% SZS status Theorem");

    // Pelletier 21
    const std::string pel21 = R"(
        fof(pel21, conjecture,
            ((? [X] : (p => f(X))) & (? [X] : (f(X) => p)))
            => (? [X] : (p <=> f(X)))).
    )";
    auto p21 = run_tptp(pel21);
    CHECK(p21.result.ok && p21.result.szs == SzsStatus::Theorem);

    // Barber paradox (Russell's paradox)
    const std::string barber = R"(
        fof(barber, conjecture,
            ~ (? [X] : ! [Y] : (shaves(X, Y) <=> ~shaves(Y, Y)))).
    )";
    auto rb = run_tptp(barber);
    CHECK(rb.result.ok && rb.result.szs == SzsStatus::Theorem);

    // Pelletier 43 (set equality via extensionality is symmetric)
    const std::string pel43 = R"(
        fof(def_q, axiom, ! [X, Y] : (q(X, Y) <=> ! [Z] : (f(Z, X) <=> f(Z, Y)))).
        fof(goal, conjecture, ! [X, Y] : (q(X, Y) => q(Y, X))).
    )";
    auto p43 = run_tptp(pel43);
    CHECK(p43.result.ok && p43.result.szs == SzsStatus::Theorem);

    std::cout << "[PASS] test_fof_pelletier_theorems\n";
    ++g_passed;
}

void test_fof_group_theory_theorem_and_countersat() {
    // Involutive group (x * x = e) is abelian: Theorem!
    const std::string involutive_group = R"(
        fof(left_id, axiom, ! [X] : mul(e, X) = X).
        fof(right_id, axiom, ! [X] : mul(X, e) = X).
        fof(assoc, axiom, ! [X, Y, Z] : mul(mul(X, Y), Z) = mul(X, mul(Y, Z))).
        fof(invol, axiom, ! [X] : mul(X, X) = e).
        fof(comm_goal, conjecture, mul(a, b) = mul(b, a)).
    )";
    auto r1 = run_tptp(involutive_group);
    CHECK(r1.result.ok);
    CHECK(r1.result.szs == SzsStatus::Theorem);
    CHECK(trim(r1.stdout_text) == "% SZS status Theorem");

    // Left identity + left inverse + associativity => right identity: Theorem!
    const std::string left_to_right_id = R"(
        fof(left_id, axiom, ! [X] : mul(e, X) = X).
        fof(left_inv, axiom, ! [X] : mul(inv(X), X) = e).
        fof(assoc, axiom, ! [X, Y, Z] : mul(mul(X, Y), Z) = mul(X, mul(Y, Z))).
        fof(right_id_goal, conjecture, ! [X] : mul(X, e) = X).
    )";
    auto r2 = run_tptp(left_to_right_id);
    CHECK(r2.result.ok && r2.result.szs == SzsStatus::Theorem);

    // Non-commutative semigroup with left-identity (order 2 countermodel: x*y = y): CounterSatisfiable!
    const std::string non_comm = R"(
        fof(left_id, axiom, ! [X] : mul(e, X) = X).
        fof(assoc, axiom, ! [X, Y, Z] : mul(mul(X, Y), Z) = mul(X, mul(Y, Z))).
        fof(false_comm, conjecture, ! [X, Y] : mul(X, Y) = mul(Y, X)).
    )";
    auto r3 = run_tptp(non_comm);
    CHECK(r3.result.ok);
    CHECK(r3.result.has_conjecture);
    CHECK(r3.result.szs == SzsStatus::CounterSatisfiable);
    CHECK(trim(r3.stdout_text) == "% SZS status CounterSatisfiable");

    // Cyclic relation with no conjecture: Satisfiable!
    const std::string cyclic_sat = R"(
        fof(serial, axiom, ! [X] : ? [Y] : r(X, Y)).
        fof(irrefl, axiom, ! [X] : ~r(X, X)).
    )";
    auto r4 = run_tptp(cyclic_sat);
    CHECK(r4.result.ok);
    CHECK(!r4.result.has_conjecture);
    CHECK(r4.result.szs == SzsStatus::Satisfiable);
    CHECK(trim(r4.stdout_text) == "% SZS status Satisfiable");

    std::cout << "[PASS] test_fof_group_theory_theorem_and_countersat\n";
    ++g_passed;
}

void test_connectives_precedence_and_roles() {
    // NAND (~&), NOR (~|), XOR (<~>), reverse implication (<=) equivalences.
    const std::string conn_thms = R"(
        fof(c_nand, conjecture,
            ((p ~& q) <=> ~(p & q))
          & ((p ~| q) <=> ~(p | q))
          & ((p <~> q) <=> ~(p <=> q))
          & ((p <= q) <=> (q => p))
          & ((p & $true) <=> p)
          & ((p | $false) <=> p)).
    )";
    auto r1 = run_tptp(conn_thms);
    CHECK(r1.result.ok && r1.result.szs == SzsStatus::Theorem);

    // Direction check for `<=`: (a <= b) with `b` and `~a` must be UNSAT.
    const std::string rev_imp_unsat = R"(
        fof(r1, axiom, a <= b).
        fof(r2, axiom, b).
        fof(r3, conjecture, a).
    )";
    CHECK(run_tptp(rev_imp_unsat).result.szs == SzsStatus::Theorem);

    // Reverse direction must be CounterSatisfiable (a <= b does NOT prove b from a).
    const std::string rev_imp_sat = R"(
        fof(r1, axiom, a <= b).
        fof(r2, axiom, a).
        fof(r3, conjecture, b).
    )";
    CHECK(run_tptp(rev_imp_sat).result.szs == SzsStatus::CounterSatisfiable);

    // Negation of non-tautology for ~&, ~|, <~>:
    CHECK(run_tptp("fof(g, conjecture, p ~& p).\n").result.szs == SzsStatus::CounterSatisfiable);
    CHECK(run_tptp("fof(g, conjecture, p ~| ~p).\n").result.szs == SzsStatus::CounterSatisfiable);
    CHECK(run_tptp("fof(g, conjecture, p <~> ~p).\n").result.szs == SzsStatus::Theorem);

    // TPTP quantifier precedence: `! [X] : p(X) => q(a)` MUST mean `(! [X] : p(X)) => q(a)`.
    // Given `~p(b)`, `p(a)`, `~q(a)`:
    //   - Under `(! [X] : p(X)) => q(a)`: antecedent is false (since ~p(b)), so SAT!
    //   - Under wrong `! [X] : (p(X) => q(a))`: X=a gives p(a)=>q(a), contradicting p(a) & ~q(a) -> UNSAT!
    const std::string prec_test = R"(
        fof(a1, axiom, ! [X] : p(X) => q(a)).
        fof(a2, axiom, ~p(b)).
        fof(a3, axiom, p(a)).
        fof(a4, axiom, ~q(a)).
    )";
    auto rp = run_tptp(prec_test);
    CHECK(rp.result.ok && rp.result.szs == SzsStatus::Satisfiable);

    // Roles: hypothesis, definition, lemma, theorem, assumption, corollary.
    const std::string roles_test = R"(
        fof(1, hypothesis, p(a)).
        fof(2, definition, ! [X] : (q(X) <=> p(X))).
        fof(3, lemma, ! [X] : (q(X) => r(X))).
        fof(4, theorem, ! [X] : (r(X) => s(X))).
        fof(5, conjecture, s(a)).
    )";
    CHECK(run_tptp(roles_test).result.szs == SzsStatus::Theorem);

    // Variable shadowing in nested quantifiers.
    const std::string shadow_test = R"(
        fof(a1, axiom, ! [X] : (p(X) => (? [X] : q(X) & p(X)))).
        fof(a2, axiom, p(a)).
        fof(g, conjecture, ? [Y] : q(Y)).
    )";
    CHECK(run_tptp(shadow_test).result.szs == SzsStatus::Theorem);

    std::cout << "[PASS] test_connectives_precedence_and_roles\n";
    ++g_passed;
}

void test_ite_formula_and_term() {
    // Formula-level $ite
    const std::string f_ite = R"(
        fof(a1, axiom, ! [X] : $ite(p(X), q(X), r(X))).
        fof(a2, axiom, ~p(a)).
        fof(g, conjecture, r(a)).
    )";
    CHECK(run_tptp(f_ite).result.szs == SzsStatus::Theorem);

    // Term-level $ite on LHS of `=`, RHS of `=`, and nested inside function call
    const std::string t_ite = R"(
        fof(a1, axiom, ! [X] : $ite(p(X), a, b) = f(X)).
        fof(a2, axiom, p(c)).
        fof(a3, axiom, ~p(d)).
        fof(g, conjecture, g(f(c)) = g($ite(p(c), a, b)) & f(c) = a & f(d) = b).
    )";
    CHECK(run_tptp(t_ite).result.szs == SzsStatus::Theorem);

    // Term-level $ite with arithmetic (absolute value >= 0)
    const std::string tff_ite = R"(
        tff(abs_type, type, my_abs : $int > $int).
        tff(abs_def, axiom, ! [X : $int] : my_abs(X) = $ite($less(X, 0), $uminus(X), X)).
        tff(goal, conjecture, my_abs(-7) = 7 & my_abs(5) = 5 & ! [X : $int] : $greatereq(my_abs(X), 0)).
    )";
    CHECK(run_tptp(tff_ite).result.szs == SzsStatus::Theorem);

    std::cout << "[PASS] test_ite_formula_and_term\n";
    ++g_passed;
}

void test_tff_multisorted_and_arithmetic() {
    // Multi-sorted pure TFF (including parenthesized type declarations & single-quoted names).
    const std::string tff_multi = R"(
        tff(s1_t, type, person : $tType).
        tff(s2_t, type, book : $tType).
        tff(f_t, type, ( favorite : (person * book) > book )).
        tff(p_t, type, likes : (person * book) > $o).
        tff(alice_t, type, alice : person).
        tff(b1_t, type, b1 : book).
        tff(ax1, axiom, ! [P : person, B : book] : likes(P, favorite(P, B))).
        tff(ax2, axiom, ! [P : person, B : book] : (likes(P, B) => likes(P, favorite(P, B)))).
        tff(goal, conjecture, ? [B : book] : likes(alice, B)).
    )";
    auto r1 = run_tptp(tff_multi);
    CHECK(r1.result.ok && r1.result.szs == SzsStatus::Theorem);
    CHECK(r1.result.num_type_decls == 6);

    // Multi-sorted pure TFF CounterSatisfiable.
    const std::string tff_multi_cs = R"(
        tff(a_t, type, alpha : $tType).
        tff(b_t, type, beta : $tType).
        tff(f_t, type, f : alpha > beta).
        tff(x_t, type, x0 : alpha).
        tff(y_t, type, y0 : beta).
        tff(goal, conjecture, f(x0) = y0).
    )";
    CHECK(run_tptp(tff_multi_cs).result.szs == SzsStatus::CounterSatisfiable);

    // TFF $int arithmetic: $sum, $difference, $product, $uminus, $less, $lesseq, $greater, $greatereq
    const std::string tff_int_thm = R"(
        tff(x_t, type, x : $int).
        tff(y_t, type, y : $int).
        tff(a1, axiom, $less(x, y)).
        tff(a2, axiom, $lesseq(y, $sum(x, 1))).
        tff(goal, conjecture,
            $difference(y, x) = 1
          & $product(2, y) = $sum($product(2, x), 2)
          & $greater($uminus(x), $uminus(y))
          & $greatereq(y, $sum(x, +1))).
    )";
    CHECK(run_tptp(tff_int_thm).result.szs == SzsStatus::Theorem);

    // TFF $int CounterSatisfiable
    const std::string tff_int_cs = R"(
        tff(x_t, type, x : $int).
        tff(a1, axiom, $greater(x, 0)).
        tff(goal, conjecture, $greater(x, 10)).
    )";
    CHECK(run_tptp(tff_int_cs).result.szs == SzsStatus::CounterSatisfiable);

    // TFF $real and $rat arithmetic + conversions ($to_real, $to_int, $is_int, $is_rat, scientific notation)
    const std::string tff_real_rat = R"(
        tff(r_t, type, r : $real).
        tff(q_t, type, q : $rat).
        tff(a1, axiom, r = $sum(1.5, -0.25)).
        tff(a2, axiom, q = $sum(3/4, 1/2)).
        tff(goal, conjecture,
            r = 1.25e0
          & $to_real(q) = r
          & $to_int(r) = 1
          & $is_int($to_real(5))
          & ~$is_int(r)
          & $is_rat(q)
          & $is_rat(3/4)).
    )";
    CHECK(run_tptp(tff_real_rat).result.szs == SzsStatus::Theorem);

    // TFF Euclidean, floor, and truncated division on negative integers + $round/$is_rat/Real quotients
    const std::string tff_div = R"(
        tff(goal, conjecture,
            $quotient_e(-7, 3) = -3 & $remainder_e(-7, 3) = 2
          & $quotient_e(-7, -3) = 3 & $remainder_e(-7, -3) = 2
          & $quotient_f(-7, -3) = 2 & $remainder_f(-7, -3) = -1
          & $quotient_t(-7, 3) = -2 & $remainder_t(-7, 3) = -1
          & $quotient_t(-7, -3) = 2 & $remainder_t(-7, -3) = -1
          & $quotient_e(3.0, 2.0) = 1.0
          & $round(2.5) = 2.0 & $round(3.5) = 4.0 & $round(-2.5) = -2.0
          & $is_rat($sum($to_int(0.5), 1))).
    )";
    CHECK(run_tptp(tff_div).result.szs == SzsStatus::Theorem);

    std::cout << "[PASS] test_tff_multisorted_and_arithmetic\n";
    ++g_passed;
}

void test_comments_quotes_distinct_and_reserved_names() {
    // Comments (% line comments, /* block comments */, nested comment delimiters inside opposite style)
    // plus SMT-LIB reserved words used as TPTP symbols, distinct objects, and single-quoted atoms.
    const std::string messy = R"(
        % Line comment with /* inside it (must NOT start block comment!)
        /* Block comment with % inside it
           and spanning multiple lines! */
        fof('ax 1', axiom, 'not'('and', "alice")).
        fof(ax_2, axiom, ! [X] : (not(and, X) => or(X))).
        fof(ax_3, axiom, $distinct(true, false, ite)).
        fof(ax_4, axiom, q('X')).
        fof(goal, conjecture,
            or("alice")
          & "alice" != "bob"
          & true != ite
          & q('X')).
        % Trailing comment with no final newline)";
    auto r = run_tptp(messy);
    CHECK(r.result.ok);
    CHECK(r.result.szs == SzsStatus::Theorem);

    // Single-quoted 'X' is a constant, NOT a variable (so q('X') does not imply q(a)).
    const std::string sq_const = R"(
        fof(a1, axiom, q('X')).
        fof(g, conjecture, q(a)).
    )";
    CHECK(run_tptp(sq_const).result.szs == SzsStatus::CounterSatisfiable);

    // Same name at multiple arities & predicate vs function in untyped FOF
    const std::string overload = R"(
        fof(a1, axiom, p & p(p) & p(p(p), p)).
        fof(g, conjecture, p & p(p) & p(p(p), p)).
    )";
    CHECK(run_tptp(overload).result.szs == SzsStatus::Theorem);

    // Distinct objects must NOT be equal
    CHECK(run_tptp("fof(g, conjecture, \"foo\" = \"bar\").\n").result.szs == SzsStatus::CounterSatisfiable);

    // Verify TPTP_i sort is registered cleanly in Theory
    SilentLogger log;
    OptionMap opts(log, false);
    HelixSolver solver(opts);
    std::ostringstream out;
    TptpDriver driver(solver, opts, out);
    auto rs = driver.solve_string("fof(a, axiom, p(c)).\n");
    CHECK(rs.ok && rs.szs == SzsStatus::Satisfiable);
    CHECK(solver.theory().lookup_sort_symbol("TPTP_i") != nullptr);

    std::cout << "[PASS] test_comments_quotes_distinct_and_reserved_names\n";
    ++g_passed;
}

void test_includes_selection_diamond_env_and_cycles() {
    namespace fs = std::filesystem;
    const fs::path tmp_root = fs::temp_directory_path() / "helix_tptp_unit_test_inc";
    std::error_code ec;
    fs::remove_all(tmp_root, ec);
    fs::create_directories(tmp_root / "sub", ec);

    // Relative include + diamond include + selective include
    write_text_file(tmp_root / "common.ax", R"(
        fof(ax_keep, axiom, ! [X] : (a(X) => b(X))).
        fof(ax_skip, axiom, ! [X] : (b(X) => c(X))).
    )");
    write_text_file(tmp_root / "left.ax", R"(
        include('common.ax').
        fof(left_ax, axiom, a(k)).
    )");
    write_text_file(tmp_root / "right.ax", R"(
        include('common.ax').
        fof(right_ax, axiom, ! [X] : (c(X) => d(X))).
    )");
    write_text_file(tmp_root / "main_diamond.p", R"(
        include('left.ax').
        include('right.ax').
        fof(goal, conjecture, d(k)).
    )");
    auto rd = run_tptp_file((tmp_root / "main_diamond.p").string());
    CHECK(rd.result.ok && rd.result.szs == SzsStatus::Theorem);

    // Selective include: include only ax_keep (NOT ax_skip), so c(k) is NOT provable!
    write_text_file(tmp_root / "main_sel.p", R"(
        include('common.ax', [ax_keep]).
        fof(base, axiom, a(k)).
        fof(goal_ok, conjecture, b(k)).
    )");
    CHECK(run_tptp_file((tmp_root / "main_sel.p").string()).result.szs == SzsStatus::Theorem);

    write_text_file(tmp_root / "main_sel_neg.p", R"(
        include('common.ax', [ax_keep]).
        fof(base, axiom, a(k)).
        fof(goal_missing, conjecture, c(k)).
    )");
    CHECK(run_tptp_file((tmp_root / "main_sel_neg.p").string()).result.szs == SzsStatus::CounterSatisfiable);

    // Direct self-include cycle guard
    write_text_file(tmp_root / "self_cyc.p", "include('self_cyc.p').\nfof(a, axiom, p).\n");
    auto r_self = run_tptp_file((tmp_root / "self_cyc.p").string());
    CHECK(!r_self.result.ok);
    CHECK(r_self.result.error.find("Cyclic include") != std::string::npos);

    // Indirect cycle guard (cyc_a -> cyc_b -> cyc_a)
    write_text_file(tmp_root / "cyc_a.p", "include('cyc_b.p').\nfof(a, axiom, p).\n");
    write_text_file(tmp_root / "cyc_b.p", "include('cyc_a.p').\nfof(b, axiom, q).\n");
    auto r_ind = run_tptp_file((tmp_root / "cyc_a.p").string());
    CHECK(!r_ind.result.ok);
    CHECK(r_ind.result.error.find("Cyclic include") != std::string::npos);

    // $TPTP environment variable resolution
    write_text_file(tmp_root / "sub" / "env_ax.ax", "fof(env_a, axiom, magic(ok)).\n");
    const char* prev_tptp = std::getenv("TPTP");
    std::string saved_tptp = prev_tptp ? prev_tptp : "";
    bool had_prev = (prev_tptp != nullptr);
    setenv("TPTP", tmp_root.string().c_str(), 1);
    auto r_env = run_tptp("include('sub/env_ax.ax').\nfof(g, conjecture, magic(ok)).\n");
    // Automatic ancestor-dir discovery (Problems/<DOM>/prob.p including 'Axioms/...') WITHOUT $TPTP set
    unsetenv("TPTP");
    write_text_file(tmp_root / "Axioms" / "GRP_TEST.ax", "fof(grp_ax, axiom, ! [X] : grp_ok(X)).\n");
    write_text_file(tmp_root / "Problems" / "GRP" / "GRP_TEST+1.p",
                    "include('Axioms/GRP_TEST.ax').\nfof(goal, conjecture, grp_ok(e)).\n");
    auto r_auto_parent = run_tptp_file((tmp_root / "Problems" / "GRP" / "GRP_TEST+1.p").string());
    if (had_prev) setenv("TPTP", saved_tptp.c_str(), 1);
    else unsetenv("TPTP");
    CHECK(r_env.result.ok && r_env.result.szs == SzsStatus::Theorem);
    CHECK(r_auto_parent.result.ok && r_auto_parent.result.szs == SzsStatus::Theorem);

    fs::remove_all(tmp_root, ec);

    std::cout << "[PASS] test_includes_selection_diamond_env_and_cycles\n";
    ++g_passed;
}

void test_errors_and_user_overrides() {
    // Unterminated block comment
    auto e1 = run_tptp("/* unterminated\nfof(a, axiom, p).\n");
    CHECK(!e1.result.ok);

    // Unbound variable in FOF
    auto e2 = run_tptp("fof(a, axiom, p(X)).\n");
    CHECK(!e2.result.ok);
    CHECK(e2.result.error.find("Unbound variable") != std::string::npos);

    // Sort mismatch in TFF
    auto e3 = run_tptp(R"(
        tff(s1, type, s1 : $tType).
        tff(s2, type, s2 : $tType).
        tff(a_t, type, a : s1).
        tff(b_t, type, b : s2).
        tff(bad, axiom, a = b).
    )");
    CHECK(!e3.result.ok);
    CHECK(e3.result.error.find("Sort mismatch") != std::string::npos);

    // User `-o` override respected: fo-sup-mode=only on a genuinely non-saturating
    // SAT problem (serial strict order, infinite models only) returns GaveUp (not FMB SAT).
    const std::string non_sat_fo_prob = R"(
        fof(a1, axiom, ! [X] : ? [Y] : r(X, Y)).
        fof(a2, axiom, ! [X, Y, Z] : ((r(X, Y) & r(Y, Z)) => r(X, Z))).
        fof(a3, axiom, ! [X] : ~r(X, X)).
    )";
    auto r_fo_only = run_tptp(non_sat_fo_prob, {{":fo-sup-mode", "only"}, {":timeout", "300"}}, true);
    CHECK(r_fo_only.result.ok);
    CHECK(r_fo_only.result.szs == SzsStatus::GaveUp);

    // Also verify :produce-models=true keeps FO complete-saturation SAT disabled on saturating SAT problems.
    const std::string sat_prob = R"(
        fof(a1, axiom, ! [X] : ? [Y] : r(X, Y)).
        fof(a2, axiom, ! [X] : ~r(X, X)).
    )";
    auto r_fo_model = run_tptp(sat_prob,
                               {{":fo-sup-mode", "only"}, {":produce-models", "true"}, {":timeout", "300"}},
                               true);
    CHECK(r_fo_model.result.ok);
    CHECK(r_fo_model.result.szs == SzsStatus::GaveUp);

    // User `-o` override respected: fmb-mode=only solves SAT problem directly
    auto r_fmb_only = run_tptp(sat_prob, {{":fmb-mode", "only"}, {":timeout", "500"}}, true);
    CHECK(r_fmb_only.result.ok);
    CHECK(r_fmb_only.result.szs == SzsStatus::Satisfiable);

    std::cout << "[PASS] test_errors_and_user_overrides\n";
    ++g_passed;
}

void test_soundness_regressions_qa() {
    // 1. FOF/CNF numeric literal canonicalization: 1 = +1, -0 = 0, 2/4 = 1/2, 1.0 = 1.00 = 1e0.
    CHECK(run_tptp("fof(a, axiom, 1 != +1).\n").result.szs == SzsStatus::Unsatisfiable);
    CHECK(run_tptp("fof(a, axiom, -0 != 0).\n").result.szs == SzsStatus::Unsatisfiable);
    CHECK(run_tptp("fof(c, conjecture, 1 = +1).\n").result.szs == SzsStatus::Theorem);
    CHECK(run_tptp("fof(a, axiom, 2/4 != 1/2).\n").result.szs == SzsStatus::Unsatisfiable);
    CHECK(run_tptp("fof(a, axiom, 1.0 != 1.00).\n").result.szs == SzsStatus::Unsatisfiable);
    CHECK(run_tptp("fof(a, axiom, 1.0 != 1e0).\n").result.szs == SzsStatus::Unsatisfiable);
    CHECK(run_tptp("fof(a, axiom, 1 = 2).\n").result.szs == SzsStatus::Unsatisfiable);
    CHECK(run_tptp("fof(a, axiom, 1 != 2).\n").result.szs == SzsStatus::Satisfiable);

    // 2. TFA division/remainder by 0 must be unspecified total functions (never falsely Theorem!).
    CHECK(run_tptp("tff(c, conjecture, $remainder_f(1, 0) = 1).\n").result.szs == SzsStatus::CounterSatisfiable);
    CHECK(run_tptp("tff(c, conjecture, $remainder_t(1, 0) = 1).\n").result.szs == SzsStatus::CounterSatisfiable);
    CHECK(run_tptp("tff(c, conjecture, $remainder_e(1.0, 0.0) = 1.0).\n").result.szs == SzsStatus::CounterSatisfiable);
    CHECK(run_tptp("tff(c, conjecture, $quotient_f(1, 0) != $quotient_e(1, 0) | $remainder_e(1, 0) = 0).\n")
              .result.szs == SzsStatus::CounterSatisfiable);
    CHECK(run_tptp("tff(c, conjecture, $quotient(1.0, 0.0) = 0.0).\n").result.szs == SzsStatus::CounterSatisfiable);
    // Congruence still holds at divisor 0.
    CHECK(run_tptp("tff(c, conjecture, ! [X : $int, Y : $int] : (X = Y => $remainder_f(X, 0) = $remainder_f(Y, 0))).\n")
              .result.szs == SzsStatus::Theorem);
    // Symbolic divisor guarded properly: when y = 0, remainder_f(1, y) is still unconstrained.
    CHECK(run_tptp("tff(y_t, type, y : $int). tff(a, axiom, y = 0). tff(c, conjecture, $remainder_f(1, y) = 1).\n")
              .result.szs == SzsStatus::CounterSatisfiable);

    // 3. $rat vs $real sort separation, $is_rat on $rat, and nonlinear $rat GaveUp guard.
    auto mix_eq = run_tptp(R"(
        tff(r_t, type, r : $real).
        tff(q_t, type, q : $rat).
        tff(a, axiom, q = r).
    )");
    CHECK(!mix_eq.result.ok);
    CHECK(mix_eq.result.error.find("Sort mismatch") != std::string::npos);

    auto mix_sum = run_tptp(R"(
        tff(r_t, type, r : $real).
        tff(q_t, type, q : $rat).
        tff(a, axiom, $sum(q, r) = r).
    )");
    CHECK(!mix_sum.result.ok);

    auto is_rat_q = run_tptp("tff(q_t, type, q : $rat).\ntff(c, conjecture, $is_rat(q)).\n");
    CHECK(is_rat_q.result.ok && is_rat_q.result.szs == SzsStatus::Theorem);

    auto is_rat_lit = run_tptp("tff(c, conjecture, $is_rat(3/4)).\n");
    CHECK(is_rat_lit.result.ok && is_rat_lit.result.szs == SzsStatus::Theorem);

    // Nonlinear $rat must NOT be unsoundly decided over Real (sqrt(2) exists in Real but not Rat!).
    auto nl_rat = run_tptp("tff(c, conjecture, ? [X : $rat] : $product(X, X) = 2/1).\n");
    CHECK(nl_rat.result.ok && nl_rat.result.szs == SzsStatus::GaveUp);
    CHECK(trim(nl_rat.stdout_text) == "% SZS status GaveUp");

    std::cout << "[PASS] test_soundness_regressions_qa\n";
    ++g_passed;
}

void test_tf1_parsing_and_monomorphization_theorems() {
    // 1. Parser AST verification: multi-arity $tType constructors, !>[A:$tType] signatures,
    //    polymorphic applications, and polymorphic quantifiers.
    {
        const std::string tf1_ast = R"(
            tff(t1, type, list : $tType > $tType).
            tff(t2, type, pair : ($tType * $tType) > $tType).
            tff(t3, type, map3 : ($tType * $tType * $tType) > $tType).
            tff(f1, type, nil : !>[A: $tType]: list(A)).
            tff(f2, type, cons : !>[A: $tType]: ((A * list(A)) > list(A))).
            tff(p1, type, mem : !>[A: $tType]: ((A * list(A)) > $o)).
            tff(ax1, axiom, ![A: $tType, X: A]: ![Xs: list(A)]: mem(A, X, cons(A, X, Xs))).
            tff(g1, conjecture, mem($int, 1, cons($int, 1, nil($int)))).
        )";
        TptpParser parser;
        TptpProblem prob = parser.parse_string(tf1_ast, "tf1_ast");
        CHECK(!prob.has_unsupported_thf);
        CHECK(prob.items.size() == 8);
        CHECK(prob.items[0].type_decl->type.is_tType && prob.items[0].type_decl->type.type_ctor_arity == 1);
        CHECK(prob.items[1].type_decl->type.is_tType && prob.items[1].type_decl->type.type_ctor_arity == 2);
        CHECK(prob.items[2].type_decl->type.is_tType && prob.items[2].type_decl->type.type_ctor_arity == 3);
        CHECK(prob.items[3].type_decl->type.type_params.size() == 1);
        CHECK(prob.items[3].type_decl->type.arg_types.empty());
        CHECK(prob.items[3].type_decl->type.ret_type.name == "list");
        CHECK(prob.items[4].type_decl->type.arg_types.size() == 2);
        CHECK(prob.items[6].formula->bound_vars.size() == 2);
        CHECK(prob.items[6].formula->bound_vars[0].is_type_var);
        CHECK(prob.items[6].formula->bound_vars[1].type_node.kind == TptpTypeNode::Kind::Var);

        auto r = run_tptp(tf1_ast);
        CHECK(r.result.ok && r.result.szs == SzsStatus::Theorem);
    }

    // 2. Polymorphic list(A) + $int arithmetic theorem
    {
        const std::string poly_list_int = R"(
            tff(list_t, type, list : $tType > $tType).
            tff(nil_t, type, nil : !>[A: $tType]: list(A)).
            tff(cons_t, type, cons : !>[A: $tType]: ((A * list(A)) > list(A))).
            tff(hd_t, type, hd : !>[A: $tType]: (list(A) > A)).
            tff(hd_ax, axiom, ![A: $tType, X: A, Xs: list(A)]: hd(A, cons(A, X, Xs)) = X).
            tff(goal, conjecture, $sum(hd($int, cons($int, 3, nil($int))), 4) = 7).
        )";
        auto r = run_tptp(poly_list_int);
        CHECK(r.result.ok && r.result.szs == SzsStatus::Theorem);
    }

    // 3. Polymorphic pair(A, B) + const + id + nested list(pair(a, b))
    {
        const std::string poly_pair = R"(
            tff(a_t, type, a : $tType).
            tff(b_t, type, b : $tType).
            tff(a0_t, type, a0 : a).
            tff(b0_t, type, b0 : b).
            tff(pair_t, type, pair : ($tType * $tType) > $tType).
            tff(list_t, type, list : $tType > $tType).
            tff(mk_pair_t, type, mk_pair : !>[A: $tType, B: $tType]: ((A * B) > pair(A, B))).
            tff(fst_t, type, fst : !>[A: $tType, B: $tType]: (pair(A, B) > A)).
            tff(snd_t, type, snd : !>[A: $tType, B: $tType]: (pair(A, B) > B)).
            tff(id_t, type, id : !>[A: $tType]: (A > A)).
            tff(const_t, type, kconst : !>[A: $tType, B: $tType]: ((A * B) > A)).
            tff(nil_t, type, nil : !>[A: $tType]: list(A)).
            tff(cons_t, type, cons : !>[A: $tType]: ((A * list(A)) > list(A))).
            tff(hd_t, type, hd : !>[A: $tType]: (list(A) > A)).
            tff(ax_id, axiom, ![A: $tType, X: A]: id(A, X) = X).
            tff(ax_k, axiom, ![A: $tType, B: $tType, X: A, Y: B]: kconst(A, B, X, Y) = X).
            tff(ax_fst, axiom, ![A: $tType, B: $tType, X: A, Y: B]: fst(A, B, mk_pair(A, B, X, Y)) = X).
            tff(ax_snd, axiom, ![A: $tType, B: $tType, X: A, Y: B]: snd(A, B, mk_pair(A, B, X, Y)) = Y).
            tff(ax_hd, axiom, ![A: $tType, X: A, Xs: list(A)]: hd(A, cons(A, X, Xs)) = X).
            tff(goal, conjecture,
                fst(a, b, hd(pair(a, b), cons(pair(a, b), mk_pair(a, b, id(a, a0), b0), nil(pair(a, b)))))
                = kconst(a, b, a0, b0)).
        )";
        auto r = run_tptp(poly_pair);
        CHECK(r.result.ok && r.result.szs == SzsStatus::Theorem);
    }

    // 4. Polymorphic universal conjecture (Skolemized to fresh witness sort) & polymorphic typeclass pred
    {
        const std::string poly_conj = R"(
            tff(id_t, type, id : !>[A: $tType]: (A > A)).
            tff(ax_id, axiom, ![A: $tType, X: A]: id(A, X) = X).
            tff(goal, conjecture, ![A: $tType, X: A]: id(A, id(A, X)) = X).
        )";
        auto r = run_tptp(poly_conj);
        CHECK(r.result.ok && r.result.szs == SzsStatus::Theorem);

        const std::string poly_typeclass = R"(
            tff(my_s, type, my_s : $tType).
            tff(cls_t, type, cls : !>[A: $tType]: $o).
            tff(ok_t, type, ok : !>[A: $tType]: $o).
            tff(a1, axiom, cls(my_s)).
            tff(a2, axiom, ![A: $tType]: (cls(A) => ok(A))).
            tff(goal, conjecture, ?[A: $tType]: ok(A)).
        )";
        auto r2 = run_tptp(poly_typeclass);
        CHECK(r2.result.ok && r2.result.szs == SzsStatus::Theorem);
    }

    std::cout << "[PASS] test_tf1_parsing_and_monomorphization_theorems\n";
    ++g_passed;
}

void test_tf1_soundness_and_unsupported_gaveup() {
    // 1. CRITICAL SAT SOUNDNESS: Satisfiable polymorphic axiom MUST return GaveUp (NEVER Satisfiable!).
    {
        const std::string poly_sat = R"(
            tff(a_t, type, a : $tType).
            tff(id_t, type, id : !>[A: $tType]: (A > A)).
            tff(ax_id, axiom, ![A: $tType, X: A]: id(A, X) = X).
        )";
        auto r = run_tptp(poly_sat);
        CHECK(r.result.ok);
        CHECK(r.result.szs == SzsStatus::GaveUp);
        CHECK(trim(r.stdout_text) == "% SZS status GaveUp");
    }

    // 2. CRITICAL COUNTERSAT SOUNDNESS: Falsifiable polymorphic conjecture MUST return GaveUp
    //    (NEVER CounterSatisfiable and NEVER falsely Theorem!).
    {
        const std::string poly_cs = R"(
            tff(a_t, type, a : $tType).
            tff(p_t, type, p : !>[A: $tType]: (A > $o)).
            tff(ax, axiom, ![X: a]: p(a, X)).
            tff(goal, conjecture, ![A: $tType, X: A]: p(A, X)).
        )";
        auto r = run_tptp(poly_cs);
        CHECK(r.result.ok);
        CHECK(r.result.szs == SzsStatus::GaveUp);
    }

    // 3. Monomorphic conjecture falsifiable over polymorphic map axioms -> GaveUp (NEVER CounterSatisfiable!).
    {
        const std::string poly_map_cs = R"(
            tff(k_t, type, key : $tType).
            tff(v_t, type, val : $tType).
            tff(map_t, type, map : ($tType * $tType) > $tType).
            tff(lookup_t, type, lookup : !>[A: $tType, B: $tType]: ((map(A, B) * A) > B)).
            tff(update_t, type, update : !>[A: $tType, B: $tType]: ((map(A, B) * A * B) > map(A, B))).
            tff(m0_t, type, m0 : map(key, val)).
            tff(k1_t, type, k1 : key).
            tff(k2_t, type, k2 : key).
            tff(v1_t, type, v1 : val).
            tff(ax, axiom, ![A: $tType, B: $tType, M: map(A, B), K: A, V: B]:
                lookup(A, B, update(A, B, M, K, V), K) = V).
            tff(goal, conjecture, lookup(key, val, update(key, val, m0, k1, v1), k2) = v1).
        )";
        auto r = run_tptp(poly_map_cs);
        CHECK(r.result.ok);
        CHECK(r.result.szs == SzsStatus::GaveUp);
    }

    // 4. Existential $tType under universal value OR universal $tType quantifier -> clean GaveUp!
    {
        const std::string ex_under_univ = R"(
            tff(a_t, type, a : $tType).
            tff(p_t, type, p : !>[A: $tType]: $o).
            tff(ax, axiom, ![X: a]: ?[A: $tType]: p(A)).
        )";
        auto r = run_tptp(ex_under_univ);
        CHECK(r.result.ok && r.result.szs == SzsStatus::GaveUp);

        // CRITICAL SOUNDNESS REGRESSION (gatekeeper #116):
        // `![A:$tType]: ?[B:$tType]: p(A, B)` + `![A:$tType]: ~p(A, A)` is SAT (e.g. B != A)!
        // Must NEVER 0-ary Skolemize B independent of A and falsely return Unsatisfiable!
        const std::string ex_under_univ_type = R"(
            tff(p_type, type, p : !>[A: $tType, B: $tType]: $o).
            tff(ax1, axiom, ![A: $tType]: ?[B: $tType]: p(A, B)).
            tff(ax2, axiom, ![A: $tType]: ~p(A, A)).
        )";
        auto r2 = run_tptp(ex_under_univ_type);
        CHECK(r2.result.ok && r2.result.szs == SzsStatus::GaveUp);

        // Dual in conjecture (negated polarity): `?[A:$tType]: ![B:$tType]: ...` -> GaveUp!
        const std::string univ_under_ex_conj = R"(
            tff(p_type, type, p : !>[A: $tType, B: $tType]: $o).
            tff(ax, axiom, ![A: $tType]: p(A, A)).
            tff(conj, conjecture, ?[A: $tType]: ![B: $tType]: p(A, B)).
        )";
        auto r3 = run_tptp(univ_under_ex_conj);
        CHECK(r3.result.ok && r3.result.szs == SzsStatus::GaveUp);
    }

    // 5. Bipolar $tType quantifier -> clean GaveUp!
    {
        const std::string bipolar_t = R"(
            tff(p_t, type, p : !>[A: $tType]: $o).
            tff(q_t, type, q : $o).
            tff(ax, axiom, (![A: $tType]: p(A)) <=> q).
        )";
        auto r = run_tptp(bipolar_t);
        CHECK(r.result.ok && r.result.szs == SzsStatus::GaveUp);
    }

    // 6. Higher-order / higher-rank function types & THF -> clean GaveUp!
    {
        const std::string ho_arg = R"(
            tff(list_t, type, list : $tType > $tType).
            tff(map_t, type, map : !>[A: $tType, B: $tType]: (((A > B) * list(A)) > list(B))).
            tff(a_t, type, a : $tType).
            tff(ax, axiom, ![X: a]: X = X).
        )";
        auto r1 = run_tptp(ho_arg);
        CHECK(r1.result.ok && r1.result.szs == SzsStatus::GaveUp);

        const std::string ho_curried = R"(
            tff(a_t, type, a : $tType).
            tff(f_t, type, f : a > a > a).
            tff(ax, axiom, ![X: a]: X = X).
        )";
        auto r2 = run_tptp(ho_curried);
        CHECK(r2.result.ok && r2.result.szs == SzsStatus::GaveUp);

        const std::string thf_prob = R"(
            thf(p_t, type, p : ($i > $o) > $o).
            thf(ax, axiom, p @ (^[X: $i]: $true)).
        )";
        auto r3 = run_tptp(thf_prob);
        CHECK(r3.result.ok && r3.result.szs == SzsStatus::GaveUp);
    }

    // 7. Strictly monomorphic uses of a polymorphic symbol (ZERO $tType quantifiers) are exact:
    //    both Theorem and CounterSatisfiable remain sound!
    {
        const std::string mono_use_cs = R"(
            tff(a_t, type, a : $tType).
            tff(c1_t, type, c1 : a).
            tff(c2_t, type, c2 : a).
            tff(id_t, type, id : !>[A: $tType]: (A > A)).
            tff(goal, conjecture, id(a, c1) = c2).
        )";
        auto r = run_tptp(mono_use_cs);
        CHECK(r.result.ok && r.result.szs == SzsStatus::CounterSatisfiable);
    }

    std::cout << "[PASS] test_tf1_soundness_and_unsupported_gaveup\n";
    ++g_passed;
}

void test_szs_finite_model_output() {
    auto extract_szs_block = [](const std::string& out,
                                const std::string& start_marker,
                                const std::string& end_marker) -> std::string {
        size_t s = out.find(start_marker);
        CHECK(s != std::string::npos);
        size_t e = out.find(end_marker, s);
        CHECK(e != std::string::npos);
        size_t line_end = out.find('\n', s);
        CHECK(line_end != std::string::npos && line_end < e);
        return out.substr(line_end + 1, e - (line_end + 1));
    };

    // 1. FOF CounterSatisfiable (semigroup with mul + nullary constant e) -> FiniteModel block
    {
        const std::string non_comm = R"(
            fof(left_id, axiom, ! [X] : mul(e, X) = X).
            fof(assoc, axiom, ! [X, Y, Z] : mul(mul(X, Y), Z) = mul(X, mul(Y, Z))).
            fof(false_comm, conjecture, ! [X, Y] : mul(X, Y) = mul(Y, X)).
        )";
        TptpDriverConfig cfg;
        cfg.print_model = true;
        auto r = run_tptp_cfg(non_comm, cfg, {}, "semigroup.p");
        CHECK(r.result.ok && r.result.szs == SzsStatus::CounterSatisfiable);
        CHECK(r.stdout_text.find("% SZS output start FiniteModel for semigroup.p") != std::string::npos);
        CHECK(r.stdout_text.find("% SZS output end FiniteModel for semigroup.p") != std::string::npos);
        CHECK(r.stdout_text.find("fi_domain") != std::string::npos);
        CHECK(r.stdout_text.find("fi_functors") != std::string::npos);
        CHECK(r.stdout_text.find("!=") != std::string::npos);
        CHECK(r.stdout_text.find("mul(") != std::string::npos);
        CHECK(r.stdout_text.find("e = ") != std::string::npos);

        // Verify the emitted FiniteModel block is valid, re-parseable TPTP syntax!
        std::string block = extract_szs_block(
            r.stdout_text,
            "% SZS output start FiniteModel for semigroup.p",
            "% SZS output end FiniteModel for semigroup.p");
        TptpParser parser;
        TptpProblem parsed = parser.parse_string(block, "model.p");
        CHECK(parsed.items.size() >= 3);
    }

    // 2. FOF Satisfiable with predicates -> fi_domain + fi_predicates
    {
        const std::string cyclic = R"(
            fof(serial, axiom, ! [X] : ? [Y] : r(X, Y)).
            fof(irrefl, axiom, ! [X] : ~r(X, X)).
        )";
        TptpDriverConfig cfg;
        cfg.print_model = true;
        auto r = run_tptp_cfg(cyclic, cfg, {}, "cyclic.p");
        CHECK(r.result.ok && r.result.szs == SzsStatus::Satisfiable);
        CHECK(r.stdout_text.find("fi_domain") != std::string::npos);
        CHECK(r.stdout_text.find("fi_predicates") != std::string::npos);
        CHECK(r.stdout_text.find("!=") != std::string::npos);
        std::string block = extract_szs_block(
            r.stdout_text,
            "% SZS output start FiniteModel for cyclic.p",
            "% SZS output end FiniteModel for cyclic.p");
        TptpParser parser;
        TptpProblem parsed = parser.parse_string(block, "model_pred.p");
        CHECK(parsed.items.size() >= 2);
    }

    // 3. TFF multi-sorted Satisfiable -> tff declarations + fi_domain + fi_functors + fi_predicates
    {
        const std::string tff_sat = R"(
            tff(a_t, type, alpha : $tType).
            tff(b_t, type, beta : $tType).
            tff(f_t, type, f : alpha > beta).
            tff(p_t, type, p : (alpha * beta) > $o).
            tff(x0_t, type, x0 : alpha).
            tff(ax, axiom, ! [X : alpha] : ? [Y : beta] : (p(X, Y) & f(X) != Y)).
        )";
        TptpDriverConfig cfg;
        cfg.print_model = true;
        auto r = run_tptp_cfg(tff_sat, cfg, {}, "tff_sat.p");
        CHECK(r.result.ok && r.result.szs == SzsStatus::Satisfiable);
        CHECK(r.stdout_text.find("% SZS output start FiniteModel for tff_sat.p") != std::string::npos);
        CHECK(r.stdout_text.find("tff(") != std::string::npos);
        CHECK(r.stdout_text.find("fi_domain") != std::string::npos);
        CHECK(r.stdout_text.find("fi_functors") != std::string::npos);
        CHECK(r.stdout_text.find("fi_predicates") != std::string::npos);
        std::string block = extract_szs_block(
            r.stdout_text,
            "% SZS output start FiniteModel for tff_sat.p",
            "% SZS output end FiniteModel for tff_sat.p");
        TptpParser parser;
        TptpProblem parsed = parser.parse_string(block, "model_tff.p");
        CHECK(parsed.items.size() >= 6);
    }

    // 4. Default (print_model = false) emits NO FiniteModel block
    {
        auto r = run_tptp("fof(s, axiom, ![X]: ?[Y]: r(X, Y)). fof(i, axiom, ![X]: ~r(X, X)).\n");
        CHECK(r.result.ok && r.result.szs == SzsStatus::Satisfiable);
        CHECK(r.stdout_text.find("FiniteModel") == std::string::npos);
    }

    std::cout << "[PASS] test_szs_finite_model_output\n";
    ++g_passed;
}

void test_szs_proof_output() {
    auto verify_proof_output = [](const std::string& tptp_input,
                                  const std::string& src_name,
                                  SzsStatus expected_szs) {
        TptpDriverConfig cfg;
        cfg.print_proof = true;
        auto r = run_tptp_cfg(tptp_input, cfg, {}, src_name);
        CHECK(r.result.ok && r.result.szs == expected_szs);
        const std::string start_m = "% SZS output start Proof for " + src_name;
        const std::string end_m = "% SZS output end Proof for " + src_name;
        size_t s = r.stdout_text.find(start_m);
        size_t e = r.stdout_text.find(end_m);
        CHECK(s != std::string::npos && e != std::string::npos && e > s);
        CHECK(r.stdout_text.find("$false") != std::string::npos);
        CHECK(r.stdout_text.find("inference(") != std::string::npos);

        // Verify the emitted TSTP proof block parses cleanly as TPTP!
        size_t line_end = r.stdout_text.find('\n', s);
        CHECK(line_end != std::string::npos && line_end < e);
        std::string block = r.stdout_text.substr(line_end + 1, e - (line_end + 1));
        TptpParser parser;
        TptpProblem parsed = parser.parse_string(block, "proof.p");
        CHECK(!parsed.items.empty());
    };

    // 1. FOF Theorem
    verify_proof_output(R"(
        fof(a1, axiom, ! [X] : (p(X) => q(X))).
        fof(a2, axiom, p(a)).
        fof(g, conjecture, q(a)).
    )", "fof_thm.p", SzsStatus::Theorem);

    // 2. CNF Unsatisfiable
    verify_proof_output(R"(
        cnf(c1, axiom, f(X) = X).
        cnf(c2, negated_conjecture, f(a) != a).
    )", "cnf_unsat.p", SzsStatus::Unsatisfiable);

    // 3. TFF arithmetic Theorem (solved by core SMT)
    verify_proof_output(R"(
        tff(x_t, type, x : $int).
        tff(a1, axiom, $greater(x, 5)).
        tff(g, conjecture, $greater($sum(x, 1), 6)).
    )", "tff_arith.p", SzsStatus::Theorem);

    // 4. Verify HelixSolver proof-trace flag defaults OFF and SMT-LIB mode is untouched
    {
        SilentLogger log;
        OptionMap opts(log, false);
        HelixSolver solver(opts);
        CHECK(!solver.tptp_proof_trace());
        CHECK(solver.active_fmb_solver() == nullptr);
        CHECK(solver.last_side_engine_tstp_proof("x").empty());
    }

    std::cout << "[PASS] test_szs_proof_output\n";
    ++g_passed;
}

void test_fuzz_audit_regressions() {
    // 1. #101 Bug 1: TPTP v10 formula subroles (`type-datatype`, `type-datatype_constructor`)
    {
        const std::string dt_sat_like = R"(
            tff(nat_type, type-datatype, nat : $tType).
            tff(zero_type, type-datatype_constructor, zero : nat).
            tff(s_type, type-datatype_constructor, s : nat > nat).
            tff(goal, conjecture, zero != s(zero)).
        )";
        // Without full algebraic datatype axioms, must parse cleanly (ok=true) and
        // soundly return GaveUp rather than bogus CounterSatisfiable!
        auto r = run_tptp(dt_sat_like);
        CHECK(r.result.ok);
        CHECK(r.result.szs == SzsStatus::GaveUp);

        const std::string dt_unsat = R"(
            tff(nat_type, type-datatype, nat : $tType).
            tff(zero_type, type-datatype_constructor, zero : nat).
            tff(ax, axiom, zero != zero).
        )";
        auto r2 = run_tptp(dt_unsat);
        CHECK(r2.result.ok && r2.result.szs == SzsStatus::Unsatisfiable);
    }

    // 2. #101 Bug 2: `$o` Boolean variables in formula position (TX0/TFF)
    {
        auto r1 = run_tptp("tff(thm, axiom, ! [X: $o] : (X)).\n");
        CHECK(r1.result.ok && r1.result.szs == SzsStatus::Unsatisfiable);

        auto r2 = run_tptp("tff(thm, axiom, ! [X: $o] : ((X) | ~(X))).\n");
        CHECK(r2.result.ok && r2.result.szs == SzsStatus::Satisfiable);

        const std::string num656 = R"(
            tff(nat_type, type, nat : $tType).
            tff(x_t, type, x : nat).
            tff(y_t, type, y : nat).
            tff(more_t, type, more : (nat * nat) > $o).
            tff(less_t, type, less : (nat * nat) > $o).
            tff(m, axiom, more(x, y)).
            tff(et, axiom, ![Xa: $o]: (~~(Xa) => (Xa))).
            tff(satz10b, axiom, ![Xx: nat, Xy: nat]:
                ~(((Xx = Xy) => ~more(Xx, Xy))
                  => ~~((more(Xx, Xy) => ~less(Xx, Xy))
                        => ~(less(Xx, Xy) => (Xx != Xy))))).
            tff(satz10g, conjecture, ~(~less(x, y) => (x = y))).
        )";
        auto r3 = run_tptp(num656);
        CHECK(r3.result.ok && r3.result.szs == SzsStatus::Theorem);

        // Non-boolean variable in formula position must still be rejected cleanly!
        auto r_bad = run_tptp("tff(bad, axiom, ![X: $i]: X).\n");
        CHECK(!r_bad.result.ok);
    }

    // 3. #110 TFF `$let` support (term-level, formula-level, and parameterized -> GaveUp)
    {
        const std::string let_term = R"(
            tff(a_t, type, a : $int).
            tff(b_t, type, b : $int).
            tff(ax1, axiom, b = $let(t : $int, t := $sum(a, 3), $sum(t, t))).
            tff(conj, conjecture, b = $sum($product(2, a), 6)).
        )";
        auto r1 = run_tptp(let_term);
        CHECK(r1.result.ok && r1.result.szs == SzsStatus::Theorem);

        const std::string let_form = R"(
            tff(a_t, type, a : $int).
            tff(conj, conjecture, $let(c : $int, c := $sum(a, 1), $greater(c, a))).
        )";
        auto r2 = run_tptp(let_form);
        CHECK(r2.result.ok && r2.result.szs == SzsStatus::Theorem);

        const std::string let_param = R"(
            tff(a_t, type, a : $int).
            tff(conj, conjecture, $let(f : $int > $int, f(X) := $sum(X, 1), f(a) = $sum(a, 1))).
        )";
        auto r3 = run_tptp(let_param);
        CHECK(r3.result.ok && r3.result.szs == SzsStatus::GaveUp);

        // Parallel (simultaneous) $let binding semantics (gatekeeper #116):
        // In `$let([a: $int, b: $int], [a := 1, b := a], ...)`, `b` MUST see outer `a` (2), NOT 1!
        const std::string let_parallel_term = R"(
            tff(a_t, type, a : $int).
            tff(ax, axiom, a = 2).
            tff(conj, conjecture, $let([a : $int, b : $int], [a := 1, b := a], b) = 2).
        )";
        auto r4 = run_tptp(let_parallel_term);
        CHECK(r4.result.ok && r4.result.szs == SzsStatus::Theorem);

        const std::string let_parallel_not_seq = R"(
            tff(a_t, type, a : $int).
            tff(ax, axiom, a = 2).
            tff(conj, conjecture, $let([a : $int, b : $int], [a := 1, b := a], b) = 1).
        )";
        auto r5 = run_tptp(let_parallel_not_seq);
        CHECK(r5.result.ok && r5.result.szs == SzsStatus::CounterSatisfiable);

        const std::string let_parallel_form = R"(
            tff(a_t, type, a : $int).
            tff(ax, axiom, a = 2).
            tff(conj, conjecture, $let([a : $int, b : $int], [a := 1, b := a], (a = 1 & b = 2))).
        )";
        auto r6 = run_tptp(let_parallel_form);
        CHECK(r6.result.ok && r6.result.szs == SzsStatus::Theorem);
    }

    // 4. #102 Bug 2: `HelixSolver::clone_declarations_to` + `define-fun-rec` +
    //    `:unsat-core-check-mode true` + `--induct=only`
    {
        struct CaptureErrorLogger : public LogProxy {
            std::vector<std::string> errors;
            CaptureErrorLogger() { set_loglevel(LOGLEVEL_ERROR); }
            void log(int level, const std::string& msg) override {
                if (level <= LOGLEVEL_ERROR) errors.push_back(msg);
            }
        };

        CaptureErrorLogger log;
        OptionMap opts(log, false);
        opts.set_from_string(":induct-mode", "only");
        opts.set_from_string(":timeout", "2000");
        HelixSolver solver(opts);
        std::ostringstream smt_out;
        SMTLIB2Parser parser(solver, opts, smt_out);
        const std::string smt_script = R"(
            (set-logic UFDTLIA)
            (set-option :produce-unsat-cores true)
            (set-option :unsat-core-check-mode true)
            (declare-datatype Lst ((nil) (cons (hd Int) (tl Lst))))
            (define-fun-rec app ((xs Lst) (ys Lst)) Lst
                (match xs ((nil ys) ((cons h t) (cons h (app t ys))))))
            (define-fun-rec rev ((xs Lst)) Lst
                (match xs ((nil nil) ((cons h t) (app (rev t) (cons h nil))))))
            (define-fun-rec len ((xs Lst)) Int
                (match xs ((nil 0) ((cons h t) (+ 1 (len t))))))
            (assert (! (not (forall ((xs Lst)) (= (len (rev xs)) (len xs)))) :named ax_0))
            (check-sat)
            (get-unsat-core)
        )";
        std::istringstream iss(smt_script);
        int rc = parser.parse_stream(iss);
        CHECK(rc == 0);
        CHECK(log.errors.empty());
        CHECK(smt_out.str().find("unsat") != std::string::npos);
        CHECK(smt_out.str().find("ax_0") != std::string::npos);
    }

    std::cout << "[PASS] test_fuzz_audit_regressions\n";
    ++g_passed;
}

void test_item_c_syn000_5_and_tf0_arith_soundness() {
    // 1. Inline SYN000_5-style TF0 arithmetic problem with nested forall-exists axioms
    //    and existential conjecture over $int/$rat/$real coercions (requires linear NNF negation for DER).
    const std::string syn000_5_inline = R"(
        tff(p_int_t, type, p_int : $int > $o).
        tff(p_rat_t, type, p_rat : $rat > $o).
        tff(p_real_t, type, p_real : $real > $o).
        tff(vars_int, axiom, ! [X : $int] : ? [Y : $int] : (p_int(X) => p_int(Y))).
        tff(vars_rat, axiom, ! [X : $rat] : ? [Y : $rat] : (p_rat(X) => p_rat(Y))).
        tff(vars_real, axiom, ! [X : $real] : ? [Y : $real] : (p_real(X) => p_real(Y))).
        tff(q_e_rat, axiom, p_rat($quotient_e(3/9, 3/9))).
        tff(q_f_real, axiom, p_real($quotient_f(3.3, 3.3))).
        tff(r_t_int, axiom, p_int($remainder_t(-7, 3))).
        tff(fl_real, axiom, p_real($floor(3.3))).
        tff(cl_rat, axiom, p_rat($ceiling(3/9))).
        tff(tr_real, axiom, p_real($truncate(-3.3))).
        tff(is_rat_r, axiom, ? [X : $real] : $is_rat(X)).
        tff(mixed, conjecture,
            ? [X : $int, Y : $rat, Z : $real] :
              ( Y = $to_rat($sum(X, 2))
              & ($less($to_int(Y), 3) | $greater($to_real(Y), 3.3)) )).
    )";
    auto r_inline = run_tptp(syn000_5_inline, {{":timeout", "1500"}});
    CHECK(r_inline.result.ok && r_inline.result.szs == SzsStatus::Theorem);

    // 2. Exact constant-folding soundness for $round (half-to-even), $floor, $ceiling, $truncate,
    //    $to_int, $quotient_{e,f,t}, $remainder_{e,f,t} across $int/$rat/$real.
    const std::string arith_folding = R"(
        tff(goal, conjecture,
            $floor(3.3) = 3.0 & $floor(-3.3) = -4.0
          & $ceiling(3.3) = 4.0 & $ceiling(-3.3) = -3.0
          & $truncate(3.3) = 3.0 & $truncate(-3.3) = -3.0
          & $round(2.5) = 2.0 & $round(3.5) = 4.0
          & $round(-2.5) = -2.0 & $round(-1.5) = -2.0 & $round(-3.5) = -4.0
          & $round(2.3) = 2.0 & $round(2.7) = 3.0 & $round(-2.3) = -2.0 & $round(-2.7) = -3.0
          & $to_int(3/9) = 0 & $to_int(-3/9) = -1 & $to_int(3.3) = 3
          & $quotient_e(3/9, 3/9) = 1/1 & $remainder_e(3/9, 3/9) = 0/1
          & $quotient_e(-7, 3) = -3 & $remainder_e(-7, 3) = 2
          & $quotient_e(7, -3) = -2 & $remainder_e(7, -3) = 1
          & $quotient_f(-7, -3) = 2 & $remainder_f(-7, -3) = -1
          & $quotient_t(-7, 3) = -2 & $remainder_t(-7, 3) = -1).
    )";
    auto r_fold = run_tptp(arith_folding);
    CHECK(r_fold.result.ok && r_fold.result.szs == SzsStatus::Theorem);

    // 3. Linear $rat multiplication with compound constant factor works, while nonlinear $rat stays GaveUp,
    //    and div-by-0 MUST remain uninterpreted (never folded!).
    const std::string rat_lin_const = R"(
        tff(x_t, type, x : $rat).
        tff(a1, axiom, x = 6/1).
        tff(g, conjecture, $product(x, $sum(1/2, 1/3)) = 5/1).
    )";
    CHECK(run_tptp(rat_lin_const).result.szs == SzsStatus::Theorem);
    CHECK(run_tptp("tff(c, conjecture, ? [X : $rat] : $product(X, X) = 2/1).\n").result.szs == SzsStatus::GaveUp);
    CHECK(run_tptp("tff(c, conjecture, $quotient_e(3, 0) = 0).\n").result.szs == SzsStatus::CounterSatisfiable);
    CHECK(run_tptp("tff(c, conjecture, $quotient(3/9, 0/1) = 0/1).\n").result.szs == SzsStatus::CounterSatisfiable);
    CHECK(run_tptp("tff(r_t, type, r : $real). tff(c, conjecture, $to_real($to_rat(r)) = r).\n").result.szs == SzsStatus::GaveUp);

    // 4. Actual TPTP-v10.0.1 SYN000_5.p if present on machine.
    const std::string syn000_5_path = "/Users/rainoftime/Downloads/TPTP-v10.0.1/Problems/SYN/SYN000_5.p";
    if (std::filesystem::exists(syn000_5_path)) {
        auto r_file = run_tptp_file(syn000_5_path, {{":timeout", "1500"}});
        CHECK(r_file.result.ok);
        CHECK(r_file.result.szs == SzsStatus::Theorem);
    }

    std::cout << "[PASS] test_item_c_syn000_5_and_tf0_arith_soundness\n";
    ++g_passed;
}

void test_item_c_core_fallback_budget_reservation() {
    // Self-contained FOF benchmark with non-saturating axioms + E-matching theorem.
    const std::string fof_ematch = R"(
        fof(a1, axiom, p(a)).
        fof(a2, axiom, ! [X] : (p(X) => p(f(X)))).
        fof(a3, axiom, ! [X] : (p(f(f(X))) => q(X))).
        fof(g, conjecture, q(a)).
    )";
    auto r1 = run_tptp(fof_ematch, {{":timeout", "1000"}});
    CHECK(r1.result.ok && r1.result.szs == SzsStatus::Theorem);

    // Fast TPTP CDCL(T)-only benchmark (FO & FMB both fail; tests core fallback in both Release and ASan).
    const std::string set155_path = "/Users/rainoftime/Downloads/TPTP-v10.0.1/Problems/SET/SET155+4.p";
    if (std::filesystem::exists(set155_path)) {
        auto r_set = run_tptp_file(set155_path, {{":timeout", "1500"}});
        CHECK(r_set.result.ok);
        CHECK(r_set.result.szs == SzsStatus::Theorem);
    }

    // Actual TPTP-v10.0.1 NUM443+4.p at strict -t 1500 (Release builds; -O0+ASan is ~12x slower).
#if defined(NDEBUG)
    bool is_sanitized = false;
#if defined(__has_feature)
#if __has_feature(address_sanitizer) || __has_feature(undefined_behavior_sanitizer)
    is_sanitized = true;
#endif
#endif
    const std::string num443_path = "/Users/rainoftime/Downloads/TPTP-v10.0.1/Problems/NUM/NUM443+4.p";
    if (!is_sanitized && std::filesystem::exists(num443_path)) {
        auto r_num = run_tptp_file(num443_path, {{":timeout", "1500"}});
        CHECK(r_num.result.ok);
        CHECK(r_num.result.szs == SzsStatus::Theorem);
    }
#endif

    std::cout << "[PASS] test_item_c_core_fallback_budget_reservation\n";
    ++g_passed;
}

void test_item_a_tptp_allow_fo_sat_gating() {
    // 1. Default non-portfolio side-engine options remain OFF, and tptp_allow_fo_sat defaults false.
    {
        SilentLogger log;
        OptionMap opts(log, false);
        CHECK(opts.induct_mode() == SideEngineMode::OFF);
        CHECK(opts.fmb_mode() == SideEngineMode::OFF);
        CHECK(opts.fo_sup_mode() == SideEngineMode::OFF);
        CHECK(!opts.fo_sine());

        HelixSolver solver(opts);
        CHECK(!solver.tptp_allow_fo_sat());
        solver.set_tptp_allow_fo_sat(true);
        CHECK(solver.tptp_allow_fo_sat());
        solver.set_tptp_allow_fo_sat(false);
        CHECK(!solver.tptp_allow_fo_sat());
    }

    // 2. TptpDriver RAII guard always restores tptp_allow_fo_sat() to false (normal and GaveUp paths).
    {
        SilentLogger log;
        OptionMap opts(log, false);
        HelixSolver solver(opts);
        std::ostringstream out;
        TptpDriver drv(solver, opts, out);
        auto r1 = drv.solve_string("fof(a, axiom, ![X]: (p(X) => p(X))).\n");
        CHECK(r1.ok && !solver.tptp_allow_fo_sat());

        HelixSolver solver2(opts);
        std::ostringstream out2;
        TptpDriver drv2(solver2, opts, out2);
        auto r2 = drv2.solve_string("thf(a, axiom, $true).\n");
        CHECK(r2.ok && r2.szs == SzsStatus::GaveUp && !solver2.tptp_allow_fo_sat());
    }

    // 3. Disabled when print_model=true, :produce-models=true, or :model-check-mode=true.
    {
        const std::string sat_prob = R"(
            fof(a1, axiom, ! [X] : ? [Y] : r(X, Y)).
            fof(a2, axiom, ! [X] : ~r(X, X)).
        )";
        TptpDriverConfig cfg;
        cfg.print_model = true;
        cfg.respect_user_side_engines = true;
        auto r_pm = run_tptp_cfg(sat_prob, cfg, {{":fo-sup-mode", "only"}, {":timeout", "300"}});
        CHECK(r_pm.result.ok && r_pm.result.szs == SzsStatus::GaveUp);

        auto r_mc = run_tptp(sat_prob,
                             {{":fo-sup-mode", "only"}, {":model-check-mode", "true"}, {":timeout", "300"}},
                             true);
        CHECK(r_mc.result.ok && r_mc.result.szs == SzsStatus::GaveUp);
    }

    // 4. TF1 approximated problem NEVER returns Satisfiable even when non-model TPTP mode is used.
    {
        const std::string poly_sat = R"(
            tff(a_t, type, a : $tType).
            tff(p_t, type, p : !>[A: $tType]: (A > $o)).
            tff(ax, axiom, ![A: $tType, X: A]: (p(A, X) | ~p(A, X))).
        )";
        auto r_poly = run_tptp(poly_sat, {{":timeout", "500"}});
        CHECK(r_poly.result.ok && r_poly.result.szs == SzsStatus::GaveUp);
    }

    std::cout << "[PASS] test_item_a_tptp_allow_fo_sat_gating\n";
    ++g_passed;
}

void test_item_1b_and_f_portfolio_ufdtlia_and_fast_probe() {
    // 1. Item 1b: UFDTLIA large/VC strategy vs small inductive UFDT strategy differentiation.
    {
        PortfolioFeatures vc_ufdtlia;
        vc_ufdtlia.has_quantifiers = true;
        vc_ufdtlia.has_datatypes = true;
        vc_ufdtlia.has_arithmetic = true;
        vc_ufdtlia.has_integers = true;
        vc_ufdtlia.has_patterns = true;
        vc_ufdtlia.large_input = true;
        vc_ufdtlia.total_timeout_ms = 2000;
        PortfolioStrategy s_vc = PortfolioDriver::get_strategy(false, "UFDTLIA", vc_ufdtlia);
        CHECK(s_vc.stages.size() == 4);
        CHECK(s_vc.stages[0].label == "ufdtlia-default");
        CHECK(s_vc.stages[0].timeout_fraction >= 0.35);
        CHECK(s_vc.stages[1].label == "ufdtlia-fo-sine");
        CHECK(s_vc.stages[1].timeout_fraction >= 0.25);
        CHECK(s_vc.stages[2].label == "ufdtlia-fo-sup");
        CHECK(s_vc.stages[3].label == "ufdtlia-induct");

        // Pattern-annotated UFDTLIA (even if <25KB) also selects VC schedule.
        PortfolioFeatures pat_ufdtlia = vc_ufdtlia;
        pat_ufdtlia.large_input = false;
        PortfolioStrategy s_pat = PortfolioDriver::get_strategy(false, "UFDTLIA", pat_ufdtlia);
        CHECK(s_pat.stages.size() == 4);
        CHECK(s_pat.stages[0].label == "ufdtlia-default");
        CHECK(s_pat.stages[1].label == "ufdtlia-fo-sine");

        // Long timeout (two-round) large/VC UFDTLIA schedule.
        PortfolioFeatures long_vc = vc_ufdtlia;
        long_vc.total_timeout_ms = 60000;
        PortfolioStrategy s_long = PortfolioDriver::get_strategy(false, "UFDTLIA", long_vc);
        CHECK(s_long.stages.size() >= 6);
        CHECK(s_long.stages[0].label == "ufdtlia-default-fast");
        CHECK(s_long.stages[1].label == "ufdtlia-fo-sine-fast");

        // Large/VC pure UFDT separates from small inductive UFDT.
        PortfolioFeatures vc_ufdt;
        vc_ufdt.has_quantifiers = true;
        vc_ufdt.has_datatypes = true;
        vc_ufdt.has_patterns = true;
        vc_ufdt.total_timeout_ms = 2000;
        PortfolioStrategy s_ufdt_vc = PortfolioDriver::get_strategy(false, "UFDT", vc_ufdt);
        CHECK(s_ufdt_vc.stages.size() == 4);
        CHECK(s_ufdt_vc.stages[0].label == "ufdt-vc-default");
        CHECK(s_ufdt_vc.stages[0].timeout_fraction >= 0.35);
        CHECK(s_ufdt_vc.stages[1].label == "ufdt-vc-fo-sine");

        // Small inductive UFDT / UFDTLIA keeps induction & FMB slices strong!
        PortfolioFeatures small_dt;
        small_dt.has_quantifiers = true;
        small_dt.has_datatypes = true;
        small_dt.has_arithmetic = true;
        small_dt.has_integers = true;
        small_dt.large_input = false;
        small_dt.has_patterns = false;
        small_dt.total_timeout_ms = 2000;
        PortfolioStrategy s_small = PortfolioDriver::get_strategy(false, "UFDTLIA", small_dt);
        CHECK(s_small.stages.size() == 4);
        CHECK(s_small.stages[0].label == "ufdt-default");
        CHECK(s_small.stages[1].label == "ufdt-fmb");
        CHECK(s_small.stages[2].label == "ufdt-fo-sup");
        CHECK(s_small.stages[3].label == "ufdt-induct");
    }

    // 2. Dry-run accurately detects :pattern annotations in UFDTLIA and does NOT run probe or fork.
    {
        SilentLogger log;
        OptionMap opts(log, true);
        opts.set_from_string(smtlib::PRINT_SUCCESS, "false");
        opts.set_from_string(smtlib::TIMEOUT, "2000");
        HelixSolver slv(opts);
        opts.started();
        std::ostringstream oss;
        PortfolioConfig pcfg;
        pcfg.dry_run = true;
        pcfg.max_jobs = 4;
        PortfolioDriver drv(slv, opts, oss, pcfg);
        const std::string vc_smt = R"(
            (set-logic UFDTLIA)
            (declare-datatype Pair ((mk (fst Int) (snd Int))))
            (declare-fun f (Pair) Int)
            (assert (forall ((p Pair)) (! (= (f p) (+ (fst p) 1)) :pattern ((f p)))))
            (assert (= (f (mk 3 4)) 4))
            (check-sat)
        )";
        int rc = drv.run_script(vc_smt, "<vc_dry>");
        CHECK(rc == 0);
        CHECK(!drv.last_used_fast_probe());
        CHECK(!drv.last_used_fork_pool());
        CHECK(oss.str().find("pat=true") != std::string::npos);
        CHECK(oss.str().find("ufdtlia-default") != std::string::npos);
        CHECK(oss.str().find("ufdtlia-fo-sine") != std::string::npos);
    }

    // 3. Item F: Zero-fork fast probe hit on SAT with --check-models + (get-model).
    {
        struct CaptureErrorLogger : public LogProxy {
            std::vector<std::string> errors;
            CaptureErrorLogger() { set_loglevel(LOGLEVEL_ERROR); }
            void log(int level, const std::string& msg) override {
                if (level <= LOGLEVEL_ERROR) errors.push_back(msg);
            }
        };
        CaptureErrorLogger log;
        OptionMap opts(log, true);
        opts.set_from_string(smtlib::PRINT_SUCCESS, "false");
        opts.set_from_string(smtlib::TIMEOUT, "2000");
        opts.set_from_string(smtlib::PRODUCE_MODELS, "true");
        opts.set_from_string(smtlib::MODEL_CHECK_MODE, "true");
        HelixSolver slv(opts);
        opts.started();
        std::ostringstream oss;
        PortfolioConfig pcfg;
        pcfg.max_jobs = 4;
        PortfolioDriver drv(slv, opts, oss, pcfg);
        const std::string fast_sat = R"(
            (set-logic QF_SLIA)
            (declare-fun x () String)
            (assert (= (str.++ x "ab") "cdab"))
            (check-sat)
            (get-model)
        )";
        int rc = drv.run_script(fast_sat, "<fast_sat>");
        CHECK(rc == 0);
        CHECK(log.errors.empty());
        CHECK(drv.last_used_fast_probe());
        CHECK(!drv.last_used_fork_pool());
        CHECK(oss.str().find("sat\n") == 0);
        CHECK(oss.str().find("\"cd\"") != std::string::npos);
    }

    // 4. Item F: Zero-fork fast probe hit on UNSAT with :produce-unsat-cores + :unsat-core-check-mode.
    {
        struct CaptureErrorLogger : public LogProxy {
            std::vector<std::string> errors;
            CaptureErrorLogger() { set_loglevel(LOGLEVEL_ERROR); }
            void log(int level, const std::string& msg) override {
                if (level <= LOGLEVEL_ERROR) errors.push_back(msg);
            }
        };
        CaptureErrorLogger log;
        OptionMap opts(log, true);
        opts.set_from_string(smtlib::PRINT_SUCCESS, "false");
        opts.set_from_string(smtlib::TIMEOUT, "2000");
        opts.set_from_string(smtlib::PRODUCE_UNSAT_CORES, "true");
        opts.set_from_string(smtlib::UNSAT_CORE_CHECK_MODE, "true");
        HelixSolver slv(opts);
        opts.started();
        std::ostringstream oss;
        PortfolioConfig pcfg;
        pcfg.max_jobs = 4;
        PortfolioDriver drv(slv, opts, oss, pcfg);
        const std::string fast_unsat = R"(
            (set-logic UFDTLIA)
            (declare-datatype Pair ((mk (fst Int) (snd Int))))
            (declare-fun f (Pair) Int)
            (assert (! (forall ((p Pair)) (! (= (f p) (+ (fst p) 1)) :pattern ((f p)))) :named ax_f))
            (assert (! (= (f (mk 2 3)) 99) :named ax_bad))
            (check-sat)
            (get-unsat-core)
        )";
        int rc = drv.run_script(fast_unsat, "<fast_unsat>");
        CHECK(rc == 0);
        CHECK(log.errors.empty());
        CHECK(drv.last_used_fast_probe());
        CHECK(!drv.last_used_fork_pool());
        CHECK(oss.str().find("unsat\n") == 0);
        CHECK(oss.str().find("ax_f") != std::string::npos);
        CHECK(oss.str().find("ax_bad") != std::string::npos);
    }

    // 5. Item F: Fallback to COW fork pool when probe returns unknown (ZERO pollution, ZERO dup output).
    {
        SilentLogger log;
        OptionMap opts(log, true);
        opts.set_from_string(smtlib::PRINT_SUCCESS, "false");
        opts.set_from_string(smtlib::TIMEOUT, "2000");
        opts.set_from_string(smtlib::PRODUCE_MODELS, "true");
        opts.set_from_string(smtlib::MODEL_CHECK_MODE, "true");
        HelixSolver slv(opts);
        opts.started();
        std::ostringstream oss;
        PortfolioConfig pcfg;
        pcfg.max_jobs = 4;
        PortfolioDriver drv(slv, opts, oss, pcfg);
        // Pure UF serial-irreflexive formula: default CDCL(T) returns unknown immediately,
        // so probe aborts cleanly and COW fork pool's uf-fmb worker solves sat + get-model!
        const std::string fmb_fallback = R"(
            (set-logic UF)
            (echo "pre_probe_marker")
            (declare-sort U 0)
            (declare-fun r (U U) Bool)
            (assert (forall ((x U)) (exists ((y U)) (r x y))))
            (assert (forall ((x U)) (not (r x x))))
            (check-sat)
            (get-model)
        )";
        int rc = drv.run_script(fmb_fallback, "<fmb_fallback>");
        CHECK(rc == 0);
        CHECK(!drv.last_used_fast_probe());
        CHECK(drv.last_used_fork_pool());
        const std::string out = oss.str();
        size_t first_marker = out.find("pre_probe_marker");
        CHECK(first_marker != std::string::npos);
        CHECK(out.find("pre_probe_marker", first_marker + 1) == std::string::npos); // NEVER duplicated!
        CHECK(out.find("sat\n") != std::string::npos);
        CHECK(out.find("define-fun r") != std::string::npos);
    }

    std::cout << "[PASS] test_item_1b_and_f_portfolio_ufdtlia_and_fast_probe\n";
    ++g_passed;
}

} // namespace

int run_tptp_tests() {
    g_passed = 0;
    test_cnf_refutation_and_sat();
    test_fof_pelletier_theorems();
    test_fof_group_theory_theorem_and_countersat();
    test_connectives_precedence_and_roles();
    test_ite_formula_and_term();
    test_tff_multisorted_and_arithmetic();
    test_comments_quotes_distinct_and_reserved_names();
    test_includes_selection_diamond_env_and_cycles();
    test_errors_and_user_overrides();
    test_soundness_regressions_qa();
    test_tf1_parsing_and_monomorphization_theorems();
    test_tf1_soundness_and_unsupported_gaveup();
    test_szs_finite_model_output();
    test_szs_proof_output();
    test_fuzz_audit_regressions();
    test_item_c_syn000_5_and_tf0_arith_soundness();
    test_item_c_core_fallback_budget_reservation();
    test_item_a_tptp_allow_fo_sat_gating();
    test_item_1b_and_f_portfolio_ufdtlia_and_fast_probe();
    std::cout << "All " << g_passed << " TPTP unit tests passed.\n";
    return 0;
}
