#include "logic/bigint.hpp"
#include "logic/logics.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/theory.hpp"
#include "option/option_map.hpp"
#include "smtlib2/helix_solver.hpp"
#include "smtlib2/smtlib2_parser.hpp"
#include "sygus/sygus_grammar.hpp"
#include "sygus/sygus_smart_enum.hpp"
#include "sygus/sygus_solver.hpp"
#include "sygus/sygus_verifier.hpp"
#include "test_helpers.hpp"

#include <array>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

using namespace helix;
using namespace helix::sygus;

namespace {

OptionMap make_opts(helix_test::SilentLogger& log,
                    std::string_view enum_mode = "smart",
                    bool check_sol = true) {
    OptionMap opts(log, false);
    opts.set(smtlib::CHECK_SYNTH_SOL, check_sol);
    opts.set(smtlib::OPT_SYGUS_ENUM, std::string(enum_mode));
    return opts;
}

std::string run_sygus_script(const std::string& script,
                             std::string_view enum_mode,
                             bool check_sol = true) {
    helix_test::SilentLogger log;
    OptionMap opts = make_opts(log, enum_mode, check_sol);
    opts.set(smtlib::PRINT_SUCCESS, false);
    HelixSolver solver(opts);
    std::ostringstream out;
    SMTLIB2Parser parser(solver, opts, out);
    parser.set_sygus_mode(true);
    int rc = parser.parse_string(script);
    CHECK(rc == 0);
    CHECK(!parser.had_error());
    return out.str();
}

// =========================================================================
// 1. Coupled multi-function nested synthesis: f(g(x)) = x (LIA & BV8)
// =========================================================================

void test_coupled_nested_inverse_lia_and_bv8() {
    // 1a. LIA f(g(x)) = x with restricted grammars forbidding identity `x`:
    //     g only allows `(+ x 1)` or `(- x 1)`, f only allows `(+ y 1)` or `(- y 1)`.
    {
        helix_test::SilentLogger log;
        OptionMap opts = make_opts(log, "smart", true);
        Theory th(Logics::all_logic());
        SygusSolver solver(th, opts);

        TermVariable* px = th.create_term_variable("x", th.int_sort());
        TermVariable* py = th.create_term_variable("y", th.int_sort());

        auto make_shift_grammar = [&](TermVariable* p) {
            SygusGrammar g;
            g.formal_params = {p};
            NtId start = g.add_nonterminal("S", th.int_sort());
            NtId var_nt = g.add_nonterminal("V", th.int_sort());
            NtId one_nt = g.add_nonterminal("C", th.int_sort());
            g.start_nt = start;
            g.add_rule(var_nt, GrammarRule::make_var(p));
            g.add_rule(one_nt, GrammarRule::make_constant(th.numeral(1, th.int_sort())));
            g.add_rule(start, GrammarRule::make_op(smtlib::PLUS, {var_nt, one_nt}));
            g.add_rule(start, GrammarRule::make_op(smtlib::MINUS, {var_nt, one_nt}));
            return g;
        };

        SygusGrammar gf = make_shift_grammar(py);
        SygusGrammar gg = make_shift_grammar(px);
        FunctionSymbol* f = solver.synth_fun("f", std::array<TermVariable*, 1>{py}, th.int_sort(), &gf);
        FunctionSymbol* g = solver.synth_fun("g", std::array<TermVariable*, 1>{px}, th.int_sort(), &gg);
        TermVariable* vx = solver.declare_sygus_var("vx", th.int_sort());
        solver.add_constraint(th.mk_eq(th.term(f, th.term(g, vx)), vx));

        SynthResult res = solver.check_synth();
        CHECK(res.status == SynthStatus::SOLUTION);
        CHECK(res.solutions.size() == 2);
        CHECK(SygusSolver::term_matches_grammar(th, gf, res.solutions[0].body));
        CHECK(SygusSolver::term_matches_grammar(th, gg, res.solutions[1].body));
        CHECK(solver.last_smart_enum_stats().partitions_tried >= 1);
    }

    // 1b. BV8 f(g(x)) = x with restricted grammar (bvadd/bvsub/bvnot/bvxor with const 1, no plain x).
    {
        helix_test::SilentLogger log;
        OptionMap opts = make_opts(log, "smart", true);
        Theory th(Logics::all_logic());
        SygusSolver solver(th, opts);

        Sort* bv8 = th.get_bitvec_sort(8);
        TermVariable* px = th.create_term_variable("x", bv8);
        TermVariable* py = th.create_term_variable("y", bv8);

        auto make_bv_grammar = [&](TermVariable* p) {
            SygusGrammar g;
            g.formal_params = {p};
            NtId start = g.add_nonterminal("S", bv8);
            NtId v = g.add_nonterminal("V", bv8);
            NtId c = g.add_nonterminal("C", bv8);
            g.start_nt = start;
            g.add_rule(v, GrammarRule::make_var(p));
            g.add_rule(c, GrammarRule::make_constant(th.bitvec_const(BigInt(1), 8)));
            g.add_rule(start, GrammarRule::make_op(smtlib::BVADD, {v, c}));
            g.add_rule(start, GrammarRule::make_op(smtlib::BVSUB, {v, c}));
            g.add_rule(start, GrammarRule::make_op(smtlib::BVNOT, {v}));
            return g;
        };

        SygusGrammar gf = make_bv_grammar(py);
        SygusGrammar gg = make_bv_grammar(px);
        FunctionSymbol* f = solver.synth_fun("f", std::array<TermVariable*, 1>{py}, bv8, &gf);
        FunctionSymbol* g = solver.synth_fun("g", std::array<TermVariable*, 1>{px}, bv8, &gg);
        TermVariable* vx = solver.declare_sygus_var("vx", bv8);
        solver.add_constraint(th.mk_eq(th.term(f, th.term(g, vx)), vx));

        SynthResult res = solver.check_synth();
        CHECK(res.status == SynthStatus::SOLUTION);
        CHECK(res.solutions.size() == 2);
        CHECK(SygusSolver::term_matches_grammar(th, gf, res.solutions[0].body));
        CHECK(SygusSolver::term_matches_grammar(th, gg, res.solutions[1].body));
    }

    // 1c. AUTO mode automatically dispatches coupled f(g(x)) = x to SmartAstEnumerator!
    {
        helix_test::SilentLogger log;
        OptionMap opts = make_opts(log, "auto", true);
        Theory th(Logics::all_logic());
        SygusSolver solver(th, opts);

        TermVariable* px = th.create_term_variable("x", th.int_sort());
        TermVariable* py = th.create_term_variable("y", th.int_sort());
        FunctionSymbol* f = solver.synth_fun("f", std::array<TermVariable*, 1>{py}, th.int_sort());
        FunctionSymbol* g = solver.synth_fun("g", std::array<TermVariable*, 1>{px}, th.int_sort());
        TermVariable* vx = solver.declare_sygus_var("vx", th.int_sort());
        solver.add_constraint(th.mk_eq(th.term(f, th.term(g, vx)), vx));

        SynthResult res = solver.check_synth();
        CHECK(res.status == SynthStatus::SOLUTION);
        CHECK(res.solutions.size() == 2);
        CHECK(solver.last_smart_enum_stats().partitions_tried >= 1);
    }
}

// =========================================================================
// 2. Coupled multi-function linear synthesis with AnyConstant
// =========================================================================

void test_coupled_linear_with_any_constant() {
    // 2a. f(x) + g(y) = x + y + 3 with AnyConstant grammars
    {
        helix_test::SilentLogger log;
        OptionMap opts = make_opts(log, "smart", true);
        Theory th(Logics::all_logic());
        SygusSolver solver(th, opts);

        TermVariable* px = th.create_term_variable("x", th.int_sort());
        TermVariable* py = th.create_term_variable("y", th.int_sort());

        auto make_aff_grammar = [&](TermVariable* p) {
            SygusGrammar g;
            g.formal_params = {p};
            NtId s = g.add_nonterminal("S", th.int_sort());
            NtId c = g.add_nonterminal("C", th.int_sort());
            g.start_nt = s;
            g.add_rule(c, GrammarRule::make_any_constant());
            g.add_rule(s, GrammarRule::make_var(p));
            g.add_rule(s, GrammarRule::make_op(smtlib::PLUS, {s, c}));
            return g;
        };

        SygusGrammar gf = make_aff_grammar(px);
        SygusGrammar gg = make_aff_grammar(py);
        FunctionSymbol* f = solver.synth_fun("f", std::array<TermVariable*, 1>{px}, th.int_sort(), &gf);
        FunctionSymbol* g = solver.synth_fun("g", std::array<TermVariable*, 1>{py}, th.int_sort(), &gg);
        TermVariable* vx = solver.declare_sygus_var("vx", th.int_sort());
        TermVariable* vy = solver.declare_sygus_var("vy", th.int_sort());

        Term* lhs = th.term(smtlib::PLUS, std::array<Term*, 2>{th.term(f, vx), th.term(g, vy)});
        Term* rhs = th.term(smtlib::PLUS, std::array<Term*, 3>{vx, vy, th.numeral(3, th.int_sort())});
        solver.add_constraint(th.mk_eq(lhs, rhs));

        SynthResult res = solver.check_synth();
        CHECK(res.status == SynthStatus::SOLUTION);
        CHECK(res.solutions.size() == 2);
        CHECK(SygusSolver::term_matches_grammar(th, gf, res.solutions[0].body));
        CHECK(SygusSolver::term_matches_grammar(th, gg, res.solutions[1].body));
    }

    // 2b. f(x) + g(x) = 2*x + 5 with restricted grammars & AnyConstant
    {
        helix_test::SilentLogger log;
        OptionMap opts = make_opts(log, "smart", true);
        Theory th(Logics::all_logic());
        SygusSolver solver(th, opts);

        TermVariable* px = th.create_term_variable("x", th.int_sort());
        auto make_g = [&](TermVariable* p) {
            SygusGrammar g;
            g.formal_params = {p};
            NtId s = g.add_nonterminal("S", th.int_sort());
            NtId c = g.add_nonterminal("C", th.int_sort());
            g.start_nt = s;
            g.add_rule(c, GrammarRule::make_any_constant());
            g.add_rule(s, GrammarRule::make_var(p));
            g.add_rule(s, GrammarRule::make_op(smtlib::PLUS, {s, c}));
            return g;
        };

        SygusGrammar gf = make_g(px);
        SygusGrammar gg = make_g(px);
        FunctionSymbol* f = solver.synth_fun("f", std::array<TermVariable*, 1>{px}, th.int_sort(), &gf);
        FunctionSymbol* g = solver.synth_fun("g", std::array<TermVariable*, 1>{px}, th.int_sort(), &gg);
        TermVariable* vx = solver.declare_sygus_var("vx", th.int_sort());

        Term* lhs = th.term(smtlib::PLUS, std::array<Term*, 2>{th.term(f, vx), th.term(g, vx)});
        Term* rhs = th.term(smtlib::PLUS, std::array<Term*, 2>{
            th.term(smtlib::MUL, std::array<Term*, 2>{th.numeral(2, th.int_sort()), vx}),
            th.numeral(5, th.int_sort())});
        solver.add_constraint(th.mk_eq(lhs, rhs));

        SynthResult res = solver.check_synth();
        CHECK(res.status == SynthStatus::SOLUTION);
        CHECK(res.solutions.size() == 2);
        CHECK(SygusSolver::term_matches_grammar(th, gf, res.solutions[0].body));
        CHECK(SygusSolver::term_matches_grammar(th, gg, res.solutions[1].body));
    }
}

// =========================================================================
// 3. Coupled nested composition f(g(x)) = x + 2 with disjoint restricted grammars
// =========================================================================

void test_coupled_nested_disjoint_grammars() {
    helix_test::SilentLogger log;
    OptionMap opts = make_opts(log, "smart", true);
    Theory th(Logics::all_logic());
    SygusSolver solver(th, opts);

    TermVariable* px = th.create_term_variable("x", th.int_sort());
    TermVariable* py = th.create_term_variable("y", th.int_sort());

    // g only allows (+ x 1)
    SygusGrammar gg;
    gg.formal_params = {px};
    {
        NtId s = gg.add_nonterminal("S", th.int_sort());
        NtId v = gg.add_nonterminal("V", th.int_sort());
        NtId c = gg.add_nonterminal("C", th.int_sort());
        gg.start_nt = s;
        gg.add_rule(v, GrammarRule::make_var(px));
        gg.add_rule(c, GrammarRule::make_constant(th.numeral(1, th.int_sort())));
        gg.add_rule(s, GrammarRule::make_op(smtlib::PLUS, {v, c}));
    }

    // f allows (+ y c) with symbolic AnyConstant
    SygusGrammar gf;
    gf.formal_params = {py};
    {
        NtId s = gf.add_nonterminal("S", th.int_sort());
        NtId v = gf.add_nonterminal("V", th.int_sort());
        NtId c = gf.add_nonterminal("C", th.int_sort());
        gf.start_nt = s;
        gf.add_rule(v, GrammarRule::make_var(py));
        gf.add_rule(c, GrammarRule::make_any_constant());
        gf.add_rule(s, GrammarRule::make_op(smtlib::PLUS, {v, c}));
    }

    FunctionSymbol* f = solver.synth_fun("f", std::array<TermVariable*, 1>{py}, th.int_sort(), &gf);
    FunctionSymbol* g = solver.synth_fun("g", std::array<TermVariable*, 1>{px}, th.int_sort(), &gg);
    TermVariable* vx = solver.declare_sygus_var("vx", th.int_sort());
    Term* rhs = th.term(smtlib::PLUS, std::array<Term*, 2>{vx, th.numeral(2, th.int_sort())});
    solver.add_constraint(th.mk_eq(th.term(f, th.term(g, vx)), rhs));

    SynthResult res = solver.check_synth();
    CHECK(res.status == SynthStatus::SOLUTION);
    CHECK(res.solutions.size() == 2);
    CHECK(SygusSolver::term_matches_grammar(th, gf, res.solutions[0].body));
    CHECK(SygusSolver::term_matches_grammar(th, gg, res.solutions[1].body));
}

// =========================================================================
// 4. Single-function symbolic AnyConstant synthesis & multi-call sites
// =========================================================================

void test_single_fun_any_constant_and_multi_call_site() {
    // 4a. f(x) = 3*x + 7 solved symbolically in 1-2 CEGIS iterations
    {
        helix_test::SilentLogger log;
        OptionMap opts = make_opts(log, "smart", true);
        Theory th(Logics::all_logic());
        SygusSolver solver(th, opts);

        TermVariable* px = th.create_term_variable("x", th.int_sort());
        SygusGrammar g;
        g.formal_params = {px};
        NtId s = g.add_nonterminal("S", th.int_sort());
        NtId c = g.add_nonterminal("C", th.int_sort());
        g.start_nt = s;
        g.add_rule(c, GrammarRule::make_any_constant());
        g.add_rule(s, GrammarRule::make_var(px));
        g.add_rule(s, GrammarRule::make_op(smtlib::PLUS, {s, c}));
        g.add_rule(s, GrammarRule::make_op(smtlib::MUL, {c, s}));

        FunctionSymbol* f = solver.synth_fun("f", std::array<TermVariable*, 1>{px}, th.int_sort(), &g);
        TermVariable* vx = solver.declare_sygus_var("vx", th.int_sort());
        Term* rhs = th.term(smtlib::PLUS, std::array<Term*, 2>{
            th.term(smtlib::MUL, std::array<Term*, 2>{th.numeral(3, th.int_sort()), vx}),
            th.numeral(7, th.int_sort())});
        solver.add_constraint(th.mk_eq(th.term(f, vx), rhs));

        SynthResult res = solver.check_synth();
        CHECK(res.status == SynthStatus::SOLUTION);
        CHECK(res.solutions.size() == 1);
        CHECK(SygusSolver::term_matches_grammar(th, g, res.solutions[0].body));
        CHECK(solver.last_smart_enum_stats().verify_calls <= 2);
    }

    // 4b. f(x) = x + 42 with AnyConstant
    {
        helix_test::SilentLogger log;
        OptionMap opts = make_opts(log, "smart", true);
        Theory th(Logics::all_logic());
        SygusSolver solver(th, opts);

        TermVariable* px = th.create_term_variable("x", th.int_sort());
        SygusGrammar g;
        g.formal_params = {px};
        NtId s = g.add_nonterminal("S", th.int_sort());
        NtId c = g.add_nonterminal("C", th.int_sort());
        g.start_nt = s;
        g.add_rule(c, GrammarRule::make_any_constant());
        g.add_rule(s, GrammarRule::make_var(px));
        g.add_rule(s, GrammarRule::make_op(smtlib::PLUS, {s, c}));

        FunctionSymbol* f = solver.synth_fun("f", std::array<TermVariable*, 1>{px}, th.int_sort(), &g);
        TermVariable* vx = solver.declare_sygus_var("vx", th.int_sort());
        solver.add_constraint(th.mk_eq(
            th.term(f, vx),
            th.term(smtlib::PLUS, std::array<Term*, 2>{vx, th.numeral(42, th.int_sort())})));

        SynthResult res = solver.check_synth();
        CHECK(res.status == SynthStatus::SOLUTION);
        CHECK(res.solutions.size() == 1);
        CHECK(SygusSolver::term_matches_grammar(th, g, res.solutions[0].body));
        CHECK(solver.last_smart_enum_stats().verify_calls <= 2);
    }

    // 4c. Multi-call site: f(x) + f(x + 1) = 2*x + 3  (solution: f(x) = x + 1)
    {
        helix_test::SilentLogger log;
        OptionMap opts = make_opts(log, "smart", true);
        Theory th(Logics::all_logic());
        SygusSolver solver(th, opts);

        TermVariable* px = th.create_term_variable("x", th.int_sort());
        SygusGrammar g;
        g.formal_params = {px};
        NtId s = g.add_nonterminal("S", th.int_sort());
        NtId c = g.add_nonterminal("C", th.int_sort());
        g.start_nt = s;
        g.add_rule(c, GrammarRule::make_any_constant());
        g.add_rule(s, GrammarRule::make_var(px));
        g.add_rule(s, GrammarRule::make_op(smtlib::PLUS, {s, c}));

        FunctionSymbol* f = solver.synth_fun("f", std::array<TermVariable*, 1>{px}, th.int_sort(), &g);
        TermVariable* vx = solver.declare_sygus_var("vx", th.int_sort());
        Term* x_plus_1 = th.term(smtlib::PLUS, std::array<Term*, 2>{vx, th.numeral(1, th.int_sort())});
        Term* lhs = th.term(smtlib::PLUS, std::array<Term*, 2>{th.term(f, vx), th.term(f, x_plus_1)});
        Term* rhs = th.term(smtlib::PLUS, std::array<Term*, 2>{
            th.term(smtlib::MUL, std::array<Term*, 2>{th.numeral(2, th.int_sort()), vx}),
            th.numeral(3, th.int_sort())});
        solver.add_constraint(th.mk_eq(lhs, rhs));

        SynthResult res = solver.check_synth();
        CHECK(res.status == SynthStatus::SOLUTION);
        CHECK(res.solutions.size() == 1);
        CHECK(SygusSolver::term_matches_grammar(th, g, res.solutions[0].body));
    }
}

// =========================================================================
// 5. Restricted grammar symmetry-breaking soundness tests
// =========================================================================

void test_symmetry_breaking_soundness() {
    // 5a. Grammar ONLY allows `(+ x 0)` for `f(x) = x` -> MUST find `(+ x 0)`!
    {
        helix_test::SilentLogger log;
        OptionMap opts = make_opts(log, "smart", true);
        Theory th(Logics::all_logic());
        SygusSolver solver(th, opts);

        TermVariable* px = th.create_term_variable("x", th.int_sort());
        SygusGrammar g;
        g.formal_params = {px};
        NtId s = g.add_nonterminal("S", th.int_sort());
        NtId a = g.add_nonterminal("A", th.int_sort());
        NtId z = g.add_nonterminal("Z", th.int_sort());
        g.start_nt = s;
        g.add_rule(a, GrammarRule::make_var(px));
        g.add_rule(z, GrammarRule::make_constant(th.numeral(0, th.int_sort())));
        g.add_rule(s, GrammarRule::make_op(smtlib::PLUS, {a, z}));

        FunctionSymbol* f = solver.synth_fun("f", std::array<TermVariable*, 1>{px}, th.int_sort(), &g);
        TermVariable* vx = solver.declare_sygus_var("vx", th.int_sort());
        solver.add_constraint(th.mk_eq(th.term(f, vx), vx));

        SynthResult res = solver.check_synth();
        CHECK(res.status == SynthStatus::SOLUTION);
        CHECK(res.solutions.size() == 1);
        CHECK(SygusSolver::term_matches_grammar(th, g, res.solutions[0].body));
    }

    // 5b. Grammar ONLY allows `(- x x)` for `f(x) = 0` -> MUST find `(- x x)`!
    {
        helix_test::SilentLogger log;
        OptionMap opts = make_opts(log, "smart", true);
        Theory th(Logics::all_logic());
        SygusSolver solver(th, opts);

        TermVariable* px = th.create_term_variable("x", th.int_sort());
        SygusGrammar g;
        g.formal_params = {px};
        NtId s = g.add_nonterminal("S", th.int_sort());
        NtId a = g.add_nonterminal("A", th.int_sort());
        g.start_nt = s;
        g.add_rule(a, GrammarRule::make_var(px));
        g.add_rule(s, GrammarRule::make_op(smtlib::MINUS, {a, a}));

        FunctionSymbol* f = solver.synth_fun("f", std::array<TermVariable*, 1>{px}, th.int_sort(), &g);
        TermVariable* vx = solver.declare_sygus_var("vx", th.int_sort());
        solver.add_constraint(th.mk_eq(th.term(f, vx), th.numeral(0, th.int_sort())));

        SynthResult res = solver.check_synth();
        CHECK(res.status == SynthStatus::SOLUTION);
        CHECK(res.solutions.size() == 1);
        CHECK(SygusSolver::term_matches_grammar(th, g, res.solutions[0].body));
    }

    // 5c. Grammar ONLY allows `(not (not b))` for `f(b) = b` -> MUST find `(not (not b))`!
    {
        helix_test::SilentLogger log;
        OptionMap opts = make_opts(log, "smart", true);
        Theory th(Logics::all_logic());
        SygusSolver solver(th, opts);

        TermVariable* pb = th.create_term_variable("b", th.bool_sort());
        SygusGrammar g;
        g.formal_params = {pb};
        NtId s = g.add_nonterminal("S", th.bool_sort());
        NtId m = g.add_nonterminal("M", th.bool_sort());
        NtId v = g.add_nonterminal("V", th.bool_sort());
        g.start_nt = s;
        g.add_rule(v, GrammarRule::make_var(pb));
        g.add_rule(m, GrammarRule::make_op(smtlib::NOT, {v}));
        g.add_rule(s, GrammarRule::make_op(smtlib::NOT, {m}));

        FunctionSymbol* f = solver.synth_fun("f", std::array<TermVariable*, 1>{pb}, th.bool_sort(), &g);
        TermVariable* vb = solver.declare_sygus_var("vb", th.bool_sort());
        solver.add_constraint(th.mk_eq(th.term(f, vb), vb));

        SynthResult res = solver.check_synth();
        CHECK(res.status == SynthStatus::SOLUTION);
        CHECK(res.solutions.size() == 1);
        CHECK(SygusSolver::term_matches_grammar(th, g, res.solutions[0].body));
    }

    // 5d. Grammar ONLY allows `(ite b x x)` for `f(b, x) = x` -> MUST find `(ite b x x)`!
    {
        helix_test::SilentLogger log;
        OptionMap opts = make_opts(log, "smart", true);
        Theory th(Logics::all_logic());
        SygusSolver solver(th, opts);

        TermVariable* pb = th.create_term_variable("b", th.bool_sort());
        TermVariable* px = th.create_term_variable("x", th.int_sort());
        SygusGrammar g;
        g.formal_params = {pb, px};
        NtId s = g.add_nonterminal("S", th.int_sort());
        NtId c = g.add_nonterminal("C", th.bool_sort());
        NtId a = g.add_nonterminal("A", th.int_sort());
        g.start_nt = s;
        g.add_rule(c, GrammarRule::make_var(pb));
        g.add_rule(a, GrammarRule::make_var(px));
        g.add_rule(s, GrammarRule::make_op(smtlib::ITE, {c, a, a}));

        FunctionSymbol* f = solver.synth_fun(
            "f", std::array<TermVariable*, 2>{pb, px}, th.int_sort(), &g);
        TermVariable* vb = solver.declare_sygus_var("vb", th.bool_sort());
        TermVariable* vx = solver.declare_sygus_var("vx", th.int_sort());
        solver.add_constraint(th.mk_eq(th.term(f, vb, vx), vx));

        SynthResult res = solver.check_synth();
        CHECK(res.status == SynthStatus::SOLUTION);
        CHECK(res.solutions.size() == 1);
        CHECK(SygusSolver::term_matches_grammar(th, g, res.solutions[0].body));
    }
}

// =========================================================================
// 6. check-synth-next yielding distinct verified solutions with :sygus-enum smart
// =========================================================================

void test_check_synth_next_smart() {
    // 6a. Single-function check-synth-next: f(x) >= x -> 3 distinct verified solutions
    {
        helix_test::SilentLogger log;
        OptionMap opts = make_opts(log, "smart", true);
        Theory th(Logics::all_logic());
        SygusSolver solver(th, opts);

        TermVariable* px = th.create_term_variable("x", th.int_sort());
        SygusGrammar g;
        g.formal_params = {px};
        NtId s = g.add_nonterminal("S", th.int_sort());
        NtId c = g.add_nonterminal("C", th.int_sort());
        g.start_nt = s;
        g.add_rule(c, GrammarRule::make_any_constant());
        g.add_rule(s, GrammarRule::make_var(px));
        g.add_rule(s, GrammarRule::make_op(smtlib::PLUS, {s, c}));

        FunctionSymbol* f = solver.synth_fun("f", std::array<TermVariable*, 1>{px}, th.int_sort(), &g);
        TermVariable* vx = solver.declare_sygus_var("vx", th.int_sort());
        solver.add_constraint(th.term(smtlib::GEQ, std::array<Term*, 2>{th.term(f, vx), vx}));

        SynthResult r1 = solver.check_synth();
        CHECK(r1.status == SynthStatus::SOLUTION);
        SynthResult r2 = solver.check_synth_next();
        CHECK(r2.status == SynthStatus::SOLUTION);
        SynthResult r3 = solver.check_synth_next();
        CHECK(r3.status == SynthStatus::SOLUTION);

        // Verify all 3 solutions are pairwise distinct.
        SynthConjecture conj;
        conj.synth_funs = solver.synth_funs();
        conj.vars = solver.sygus_vars();
        conj.constraints = solver.constraints();
        SynthVerifier ver(th, conj);
        std::array<Term*, 1> b1{r1.solutions[0].body};
        std::array<Term*, 1> b2{r2.solutions[0].body};
        std::array<Term*, 1> b3{r3.solutions[0].body};
        CHECK(ver.are_semantically_distinct(b1, b2));
        CHECK(ver.are_semantically_distinct(b1, b3));
        CHECK(ver.are_semantically_distinct(b2, b3));
    }

    // 6b. Coupled multi-function check-synth-next: f(x) + g(y) = x + y + 3 -> 2 distinct pairs
    {
        helix_test::SilentLogger log;
        OptionMap opts = make_opts(log, "smart", true);
        Theory th(Logics::all_logic());
        SygusSolver solver(th, opts);

        TermVariable* px = th.create_term_variable("x", th.int_sort());
        TermVariable* py = th.create_term_variable("y", th.int_sort());
        auto make_g = [&](TermVariable* p) {
            SygusGrammar g;
            g.formal_params = {p};
            NtId s = g.add_nonterminal("S", th.int_sort());
            NtId c = g.add_nonterminal("C", th.int_sort());
            g.start_nt = s;
            g.add_rule(c, GrammarRule::make_any_constant());
            g.add_rule(s, GrammarRule::make_var(p));
            g.add_rule(s, GrammarRule::make_op(smtlib::PLUS, {s, c}));
            return g;
        };

        SygusGrammar gf = make_g(px);
        SygusGrammar gg = make_g(py);
        FunctionSymbol* f = solver.synth_fun("f", std::array<TermVariable*, 1>{px}, th.int_sort(), &gf);
        FunctionSymbol* g = solver.synth_fun("g", std::array<TermVariable*, 1>{py}, th.int_sort(), &gg);
        TermVariable* vx = solver.declare_sygus_var("vx", th.int_sort());
        TermVariable* vy = solver.declare_sygus_var("vy", th.int_sort());

        Term* lhs = th.term(smtlib::PLUS, std::array<Term*, 2>{th.term(f, vx), th.term(g, vy)});
        Term* rhs = th.term(smtlib::PLUS, std::array<Term*, 3>{vx, vy, th.numeral(3, th.int_sort())});
        solver.add_constraint(th.mk_eq(lhs, rhs));

        SynthResult r1 = solver.check_synth();
        CHECK(r1.status == SynthStatus::SOLUTION);
        SynthResult r2 = solver.check_synth_next();
        CHECK(r2.status == SynthStatus::SOLUTION);

        SynthConjecture conj;
        conj.synth_funs = solver.synth_funs();
        conj.vars = solver.sygus_vars();
        conj.constraints = solver.constraints();
        SynthVerifier ver(th, conj);
        std::array<Term*, 2> b1{r1.solutions[0].body, r1.solutions[1].body};
        std::array<Term*, 2> b2{r2.solutions[0].body, r2.solutions[1].body};
        CHECK(ver.are_semantically_distinct(b1, b2));
    }

    // 6c. check-synth-next exhaustion on a strictly finite 2-term grammar -> NO_SOLUTION on 3rd call
    {
        helix_test::SilentLogger log;
        OptionMap opts = make_opts(log, "smart", true);
        Theory th(Logics::all_logic());
        SygusSolver solver(th, opts);

        TermVariable* px = th.create_term_variable("x", th.int_sort());
        SygusGrammar g;
        g.formal_params = {px};
        NtId s = g.add_nonterminal("S", th.int_sort());
        NtId v = g.add_nonterminal("V", th.int_sort());
        NtId c = g.add_nonterminal("C", th.int_sort());
        g.start_nt = s;
        g.add_rule(v, GrammarRule::make_var(px));
        g.add_rule(c, GrammarRule::make_constant(th.numeral(1, th.int_sort())));
        g.add_rule(s, GrammarRule::make_var(px));
        g.add_rule(s, GrammarRule::make_op(smtlib::PLUS, {v, c}));

        FunctionSymbol* f = solver.synth_fun("f", std::array<TermVariable*, 1>{px}, th.int_sort(), &g);
        TermVariable* vx = solver.declare_sygus_var("vx", th.int_sort());
        solver.add_constraint(th.term(smtlib::GEQ, std::array<Term*, 2>{th.term(f, vx), vx}));

        SynthResult r1 = solver.check_synth();
        CHECK(r1.status == SynthStatus::SOLUTION);
        SynthResult r2 = solver.check_synth_next();
        CHECK(r2.status == SynthStatus::SOLUTION);
        SynthResult r3 = solver.check_synth_next();
        CHECK(r3.status == SynthStatus::NO_SOLUTION);
    }
}

// =========================================================================
// 7. Finite infeasible grammar vs bounded max_size (never false infeasible!)
// =========================================================================

void test_infeasible_vs_bounded_max_size() {
    // 7a. Strictly finite infeasible grammar -> NO_SOLUTION ("infeasible")
    {
        helix_test::SilentLogger log;
        OptionMap opts = make_opts(log, "smart", true);
        Theory th(Logics::all_logic());
        SygusSolver solver(th, opts);

        TermVariable* px = th.create_term_variable("x", th.int_sort());
        SygusGrammar g;
        g.formal_params = {px};
        NtId s = g.add_nonterminal("S", th.int_sort());
        NtId v = g.add_nonterminal("V", th.int_sort());
        NtId c = g.add_nonterminal("C", th.int_sort());
        g.start_nt = s;
        g.add_rule(v, GrammarRule::make_var(px));
        g.add_rule(c, GrammarRule::make_constant(th.numeral(1, th.int_sort())));
        g.add_rule(s, GrammarRule::make_var(px));
        g.add_rule(s, GrammarRule::make_op(smtlib::PLUS, {v, c}));
        CHECK(g.is_finite());

        FunctionSymbol* f = solver.synth_fun("f", std::array<TermVariable*, 1>{px}, th.int_sort(), &g);
        TermVariable* vx = solver.declare_sygus_var("vx", th.int_sort());
        solver.add_constraint(th.mk_eq(
            th.term(f, vx),
            th.term(smtlib::PLUS, std::array<Term*, 2>{vx, th.numeral(2, th.int_sort())})));

        SynthResult res = solver.check_synth();
        CHECK(res.status == SynthStatus::NO_SOLUTION);
    }

    // 7b. Infinite grammar with bounded :sygus-max-size 2 -> UNKNOWN (never false infeasible!)
    {
        helix_test::SilentLogger log;
        OptionMap opts = make_opts(log, "smart", true);
        opts.set(smtlib::SYGUS_MAX_SIZE, int64_t{2});
        Theory th(Logics::all_logic());
        SygusSolver solver(th, opts);

        TermVariable* px = th.create_term_variable("x", th.int_sort());
        SygusGrammar g;
        g.formal_params = {px};
        NtId s = g.add_nonterminal("S", th.int_sort());
        g.start_nt = s;
        g.add_rule(s, GrammarRule::make_var(px));
        g.add_rule(s, GrammarRule::make_constant(th.numeral(1, th.int_sort())));
        g.add_rule(s, GrammarRule::make_op(smtlib::PLUS, {s, s}));
        CHECK(!g.is_finite());

        FunctionSymbol* f = solver.synth_fun("f", std::array<TermVariable*, 1>{px}, th.int_sort(), &g);
        TermVariable* vx = solver.declare_sygus_var("vx", th.int_sort());
        solver.add_constraint(th.mk_eq(
            th.term(f, vx),
            th.term(smtlib::PLUS, std::array<Term*, 2>{vx, th.numeral(1, th.int_sort())})));

        SynthResult res = solver.check_synth();
        CHECK(res.status == SynthStatus::UNKNOWN);
    }

    // 7c. Finite grammar with bounded :sygus-max-size 1 (too small for (+ x 1)) -> UNKNOWN!
    {
        helix_test::SilentLogger log;
        OptionMap opts = make_opts(log, "smart", true);
        opts.set(smtlib::SYGUS_MAX_SIZE, int64_t{1});
        Theory th(Logics::all_logic());
        SygusSolver solver(th, opts);

        TermVariable* px = th.create_term_variable("x", th.int_sort());
        SygusGrammar g;
        g.formal_params = {px};
        NtId s = g.add_nonterminal("S", th.int_sort());
        NtId v = g.add_nonterminal("V", th.int_sort());
        NtId c = g.add_nonterminal("C", th.int_sort());
        g.start_nt = s;
        g.add_rule(v, GrammarRule::make_var(px));
        g.add_rule(c, GrammarRule::make_constant(th.numeral(1, th.int_sort())));
        g.add_rule(s, GrammarRule::make_var(px));
        g.add_rule(s, GrammarRule::make_op(smtlib::PLUS, {v, c}));

        FunctionSymbol* f = solver.synth_fun("f", std::array<TermVariable*, 1>{px}, th.int_sort(), &g);
        TermVariable* vx = solver.declare_sygus_var("vx", th.int_sort());
        solver.add_constraint(th.mk_eq(
            th.term(f, vx),
            th.term(smtlib::PLUS, std::array<Term*, 2>{vx, th.numeral(1, th.int_sort())})));

        SynthResult res = solver.check_synth();
        CHECK(res.status == SynthStatus::UNKNOWN);
    }
}

// =========================================================================
// 8. String synthesis, unsupported fallback (Datatype), & SyGuS-IF script modes
// =========================================================================

void test_string_fallback_and_script_modes() {
    // 8a. String synthesis via :sygus-enum smart
    {
        std::string out = run_sygus_script(R"(
            (set-logic SLIA)
            (synth-fun wrap ((s String)) String
              ((S String) (C String))
              ((S String (s (str.++ S C)))
               (C String ((Constant String)))))
            (declare-var x String)
            (constraint (= (wrap x) (str.++ x "!")))
            (check-synth)
        )", "smart");
        CHECK(out.find("(define-fun wrap ((s String)) String") != std::string::npos);
    }

    // 8b. Coupled multi-function SyGuS-IF script under both smart and auto modes
    const std::string coupled_script = R"(
        (set-logic LIA)
        (synth-fun f ((x Int)) Int
          ((S Int) (C Int))
          ((S Int (x (+ S C)))
           (C Int ((Constant Int)))))
        (synth-fun g ((y Int)) Int
          ((S Int) (C Int))
          ((S Int (y (+ S C)))
           (C Int ((Constant Int)))))
        (declare-var a Int)
        (declare-var b Int)
        (constraint (= (+ (f a) (g b)) (+ a b 3)))
        (check-synth)
    )";
    {
        std::string out_smart = run_sygus_script(coupled_script, "smart");
        CHECK(out_smart.find("(define-fun f") != std::string::npos);
        CHECK(out_smart.find("(define-fun g") != std::string::npos);

        std::string out_auto = run_sygus_script(coupled_script, "auto");
        CHECK(out_auto.find("(define-fun f") != std::string::npos);
        CHECK(out_auto.find("(define-fun g") != std::string::npos);
    }

    // 8c. Unsupported Datatype conjecture under :sygus-enum smart falls back cleanly to CegisEngine
    {
        std::string out = run_sygus_script(R"(
            (set-logic ALL)
            (declare-datatype Pair ((mk-pair (fst Int) (snd Int))))
            (synth-fun get-first ((p Pair)) Int
              ((I Int) (P Pair))
              ((I Int ((fst P) (snd P)))
               (P Pair (p))))
            (declare-var x Int)
            (declare-var y Int)
            (constraint (= (get-first (mk-pair x y)) x))
            (check-synth)
        )", "smart");
        CHECK(out.find("(define-fun get-first") != std::string::npos);
    }

    // 8d. OptionMap validation for :sygus-enum
    {
        helix_test::SilentLogger log;
        OptionMap opts(log, false);
        CHECK(opts.has_option(smtlib::OPT_SYGUS_ENUM));
        CHECK(opts.sygus_enum() == SygusEnumMode::AUTO);
        CHECK(std::get<std::string>(opts.get(smtlib::OPT_SYGUS_ENUM)) == "auto");
        opts.set_from_string(smtlib::OPT_SYGUS_ENUM, "smart");
        CHECK(opts.sygus_enum() == SygusEnumMode::SMART);
        CHECK(std::get<std::string>(opts.get(smtlib::OPT_SYGUS_ENUM)) == "smart");
        opts.set_from_string(smtlib::OPT_SYGUS_ENUM, "fast");
        CHECK(opts.sygus_enum() == SygusEnumMode::FAST);
        bool threw = false;
        try {
            opts.set_from_string(smtlib::OPT_SYGUS_ENUM, "invalid_mode");
        } catch (const SMTLIBException&) {
            threw = true;
        }
        CHECK(threw);
    }

    // 8e. Coupled 4-hole AnyConstant synthesis solved jointly in both smart & auto modes
    {
        const std::string four_hole = R"(
            (set-logic LIA)
            (synth-fun f1 ((x Int)) Int
              ((S Int) (C Int))
              ((S Int ((+ C C)))
               (C Int ((Constant Int)))))
            (synth-fun f2 ((x Int)) Int
              ((S Int) (C Int))
              ((S Int ((+ C C)))
               (C Int ((Constant Int)))))
            (declare-var vx Int)
            (constraint (= (+ (f1 vx) (f2 vx)) 10))
            (check-synth)
        )";
        std::string out_s = run_sygus_script(four_hole, "smart");
        CHECK(out_s.find("(define-fun f1") != std::string::npos);
        CHECK(out_s.find("(define-fun f2") != std::string::npos);
        std::string out_a = run_sygus_script(four_hole, "auto");
        CHECK(out_a.find("(define-fun f1") != std::string::npos);
        CHECK(out_a.find("(define-fun f2") != std::string::npos);
    }

    // 8f. Real-sort coupled synthesis + assume + cancellation respect
    {
        std::string out_real = run_sygus_script(R"(
            (set-logic LRA)
            (synth-fun f ((x Real)) Real
              ((S Real) (C Real))
              ((S Real (x (+ S C)))
               (C Real ((Constant Real)))))
            (synth-fun g ((y Real)) Real
              ((S Real) (C Real))
              ((S Real (y (+ S C)))
               (C Real ((Constant Real)))))
            (declare-var a Real)
            (declare-var b Real)
            (assume (>= a 0.0))
            (constraint (= (+ (f a) (g b)) (+ a b 2.5)))
            (check-synth)
        )", "smart");
        CHECK(out_real.find("(define-fun f") != std::string::npos);
        CHECK(out_real.find("(define-fun g") != std::string::npos);

        // Pre-cancelled TimeoutHandler returns UNKNOWN immediately.
        helix_test::SilentLogger log;
        OptionMap opts = make_opts(log, "smart", true);
        Theory th(Logics::all_logic());
        TimeoutHandler cancel_to;
        cancel_to.request_cancel();
        SygusSolver solver(th, opts, &cancel_to);
        TermVariable* px = th.create_term_variable("x", th.int_sort());
        FunctionSymbol* f = solver.synth_fun("f", std::array<TermVariable*, 1>{px}, th.int_sort());
        TermVariable* vx = solver.declare_sygus_var("vx", th.int_sort());
        solver.add_constraint(th.mk_eq(th.term(f, vx), vx));
        SynthResult res = solver.check_synth();
        CHECK(res.status == SynthStatus::UNKNOWN);
    }
}

// =========================================================================
// 9. Regression tests: 0-ary declare-const in grammars & define-fun fallback
// =========================================================================

void test_declare_const_and_define_fun_fallback() {
    // 9a. Single-fun 0-ary declare-const in finite grammar under :sygus-enum smart
    {
        std::string out = run_sygus_script(R"(
            (set-logic LIA)
            (declare-const c Int)
            (synth-fun f ((x Int)) Int ((S Int)) ((S Int (x c))))
            (declare-var a Int)
            (constraint (= (f a) c))
            (check-synth)
        )", "smart");
        CHECK(out.find("infeasible") == std::string::npos);
        CHECK(out.find("(define-fun f ((x Int)) Int c)") != std::string::npos);
    }

    // 9b. Coupled multi-fun 0-ary declare-const in finite grammar under default :sygus-enum auto & smart
    const std::string coupled_const = R"(
        (set-logic LIA)
        (declare-const c Int)
        (synth-fun f ((x Int)) Int ((S Int)) ((S Int (x c))))
        (synth-fun g ((x Int)) Int ((S Int)) ((S Int (x c))))
        (declare-var a Int)
        (constraint (= (+ (f a) (g a)) (+ a c)))
        (check-synth)
    )";
    {
        std::string out_auto = run_sygus_script(coupled_const, "auto");
        CHECK(out_auto.find("infeasible") == std::string::npos);
        CHECK(out_auto.find("(define-fun f") != std::string::npos);
        CHECK(out_auto.find("(define-fun g") != std::string::npos);

        std::string out_smart = run_sygus_script(coupled_const, "smart");
        CHECK(out_smart.find("infeasible") == std::string::npos);
        CHECK(out_smart.find("(define-fun f") != std::string::npos);
        CHECK(out_smart.find("(define-fun g") != std::string::npos);
    }

    // 9c. define-fun containing a quantifier in a grammar rule cleanly falls back to CegisEngine
    {
        std::string out = run_sygus_script(R"(
            (set-logic LIA)
            (define-fun always_t ((y Int)) Bool (exists ((z Int)) (= z y)))
            (synth-fun f ((x Int)) Bool
              ((B Bool) (I Int))
              ((B Bool ((always_t I)))
               (I Int (x))))
            (declare-var a Int)
            (constraint (f a))
            (check-synth)
        )", "smart");
        CHECK(out.find("infeasible") == std::string::npos);
        CHECK(out.find("(define-fun f ((x Int)) Bool") != std::string::npos);
    }

    // 9d. define-fun containing a Datatype inside a Bool-returning constraint falls back cleanly
    {
        std::string out = run_sygus_script(R"(
            (set-logic ALL)
            (declare-datatype Box ((mk-box (val Int))))
            (define-fun eq_box ((x Int) (y Int)) Bool (= (val (mk-box x)) y))
            (synth-fun f ((x Int)) Int
              ((I Int))
              ((I Int (x (+ I 1)))))
            (declare-var a Int)
            (constraint (eq_box (f a) a))
            (check-synth)
        )", "smart");
        CHECK(out.find("infeasible") == std::string::npos);
        CHECK(out.find("(define-fun f ((x Int)) Int x)") != std::string::npos);
    }

    // 9e. Supported LIA define-fun in grammar & constraint works directly in SmartAstEnumerator
    {
        std::string out = run_sygus_script(R"(
            (set-logic LIA)
            (define-fun inc ((y Int)) Int (+ y 1))
            (synth-fun f ((x Int)) Int
              ((I Int))
              ((I Int (x (inc I)))))
            (declare-var a Int)
            (constraint (= (f a) (inc a)))
            (check-synth)
        )", "smart");
        CHECK(out.find("(define-fun f ((x Int)) Int") != std::string::npos);
    }
}

void test_smart_enum_enhancements() {
    // 10a. Associativity right-spine canonicalization compatible with commutative ordering
    // (3-way sum x + y + z and non-commutative 3-way str.++).
    {
        std::string out = run_sygus_script(R"(
            (set-logic LIA)
            (synth-fun f ((x Int) (y Int) (z Int)) Int
              ((I Int))
              ((I Int (x y z (+ I I)))))
            (declare-var a Int)
            (declare-var b Int)
            (declare-var c Int)
            (constraint (= (f a b c) (+ a (+ b c))))
            (check-synth)
        )", "smart");
        CHECK(out.find("infeasible") == std::string::npos);
        CHECK(out.find("(define-fun f") != std::string::npos);
    }
    {
        std::string out = run_sygus_script(R"(
            (set-logic SLIA)
            (synth-fun f ((x String) (y String) (z String)) String
              ((S String))
              ((S String (x y z (str.++ S S)))))
            (declare-var a String)
            (declare-var b String)
            (declare-var c String)
            (constraint (= (f a b c) (str.++ (str.++ a b) c)))
            (check-synth)
        )", "smart");
        CHECK(out.find("infeasible") == std::string::npos);
        CHECK(out.find("(define-fun f") != std::string::npos);
    }

    // 10b. Pure constant/hole folding soundness:
    //   - With AnyConstant: (+ x C) solves f(x) = x + 7 cleanly.
    //   - WITHOUT AnyConstant (restricted grammar only having 1 and +): MUST still solve f(x) = 2!
    {
        std::string out = run_sygus_script(R"(
            (set-logic LIA)
            (synth-fun f ((x Int)) Int
              ((I Int))
              ((I Int (x 1 (+ I I)))))
            (declare-var a Int)
            (constraint (= (f a) 2))
            (check-synth)
        )", "smart");
        CHECK(out.find("infeasible") == std::string::npos);
        CHECK(out.find("(define-fun f ((x Int)) Int (+ 1 1))") != std::string::npos);
    }

    // 10c. Array synthesis (single & coupled multi-function) directly in SmartAstEnumerator.
    {
        std::string out = run_sygus_script(R"(
            (set-logic ALIA)
            (synth-fun f ((a (Array Int Int)) (i Int)) Int
              ((I Int))
              ((I Int (i 0 1 (select a I) (+ I I)))))
            (declare-var arr (Array Int Int))
            (declare-var idx Int)
            (constraint (= (f arr idx) (+ (select arr idx) 1)))
            (check-synth)
        )", "smart");
        CHECK(out.find("infeasible") == std::string::npos);
        CHECK(out.find("(define-fun f") != std::string::npos);
    }
    {
        std::string out = run_sygus_script(R"(
            (set-logic ALIA)
            (synth-fun f ((a (Array Int Int)) (i Int) (v Int)) (Array Int Int)
              ((A (Array Int Int)))
              ((A (Array Int Int) (a (store A i v)))))
            (synth-fun g ((a (Array Int Int)) (i Int)) Int
              ((I Int))
              ((I Int (i (select a I)))))
            (declare-var arr (Array Int Int))
            (declare-var idx Int)
            (declare-var val Int)
            (constraint (= (g (f arr idx val) idx) val))
            (check-synth)
        )", "auto");
        CHECK(out.find("infeasible") == std::string::npos);
        CHECK(out.find("(define-fun f") != std::string::npos);
        CHECK(out.find("(define-fun g") != std::string::npos);
    }

    // 10d. FloatingPoint synthesis (Float16) with fp.abs / fp.neg directly in SmartAstEnumerator.
    {
        std::string out = run_sygus_script(R"(
            (set-logic ALL)
            (synth-fun f ((x (_ FloatingPoint 5 11))) (_ FloatingPoint 5 11)
              ((F (_ FloatingPoint 5 11)))
              ((F (_ FloatingPoint 5 11) (x (fp.neg F) (fp.abs F)))))
            (declare-var a (_ FloatingPoint 5 11))
            (constraint (= (f a) (fp.abs a)))
            (check-synth)
        )", "smart");
        CHECK(out.find("infeasible") == std::string::npos);
        CHECK(out.find("(define-fun f") != std::string::npos);
    }

    // 10e. Default :sygus-enum auto dispatches single-fun user grammar with AnyConstant (>3 holes!).
    {
        std::string out = run_sygus_script(R"(
            (set-logic LIA)
            (synth-fun f ((x Int)) Int
              ((S Int) (C Int))
              ((S Int ((+ (+ x C) (+ C (+ C C)))))
               (C Int ((Constant Int)))))
            (declare-var a Int)
            (constraint (= (f a) (+ a 100)))
            (check-synth)
        )", "auto");
        CHECK(out.find("infeasible") == std::string::npos);
        CHECK(out.find("(define-fun f") != std::string::npos);
    }

    // 10f. Constraint literal seed extraction solves point-specific LIA linear template cleanly.
    {
        std::string out = run_sygus_script(R"(
            (set-logic LIA)
            (synth-fun f ((x Int)) Int
              ((I Int) (C Int))
              ((I Int (x C (+ I I) (* C x)))
               (C Int ((Constant Int)))))
            (declare-var a Int)
            (constraint (=> (= a 42) (= (f a) 133)))
            (constraint (= (f a) (+ (* 3 a) 7)))
            (check-synth)
        )", "smart");
        CHECK(out.find("infeasible") == std::string::npos);
        CHECK(out.find("(define-fun f") != std::string::npos);
    }
}

} // namespace

int run_sygus_smart_enum_tests() {
    test_coupled_nested_inverse_lia_and_bv8();
    test_coupled_linear_with_any_constant();
    test_coupled_nested_disjoint_grammars();
    test_single_fun_any_constant_and_multi_call_site();
    test_symmetry_breaking_soundness();
    test_check_synth_next_smart();
    test_infeasible_vs_bounded_max_size();
    test_string_fallback_and_script_modes();
    test_declare_const_and_define_fun_fallback();
    test_smart_enum_enhancements();
    std::cout << "test_sygus_smart_enum: ALL PASSED\n";
    return 0;
}
