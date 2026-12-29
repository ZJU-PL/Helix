#include "test_helpers.hpp"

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

    // User `-o` override respected: fo-sup-mode=only on a SAT problem returns GaveUp (not FMB SAT)
    const std::string sat_prob = R"(
        fof(a1, axiom, ! [X] : ? [Y] : r(X, Y)).
        fof(a2, axiom, ! [X] : ~r(X, X)).
    )";
    auto r_fo_only = run_tptp(sat_prob, {{":fo-sup-mode", "only"}, {":timeout", "300"}}, true);
    CHECK(r_fo_only.result.ok);
    CHECK(r_fo_only.result.szs == SzsStatus::GaveUp);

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
    std::cout << "All " << g_passed << " TPTP unit tests passed.\n";
    return 0;
}
