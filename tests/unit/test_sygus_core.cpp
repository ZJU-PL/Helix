#include "logic/bigint.hpp"
#include "logic/logics.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/theory.hpp"
#include "option/option_map.hpp"
#include "sygus/sygus_cegis.hpp"
#include "sygus/sygus_grammar.hpp"
#include "sygus/sygus_solver.hpp"
#include "sygus/sygus_verifier.hpp"
#include "test_helpers.hpp"

#include <array>
#include <iostream>
#include <vector>

using namespace helix;
using namespace helix::sygus;

namespace {

OptionMap make_sygus_opts(helix_test::SilentLogger& log, bool check_sol = true) {
    OptionMap opts(log, false);
    opts.set(smtlib::CHECK_SYNTH_SOL, check_sol);
    return opts;
}

// =========================================================================
// 1. CLIA: max2 and max3 (with --check-synth-sol)
// =========================================================================

void test_clia_max2_and_max3() {
    helix_test::SilentLogger log;
    OptionMap opts = make_sygus_opts(log, true);

    // max2 with default grammar
    {
        Theory th(Logics::all_logic());
        SygusSolver solver(th, opts);
        TermVariable* px = th.create_term_variable("x", th.int_sort());
        TermVariable* py = th.create_term_variable("y", th.int_sort());
        FunctionSymbol* max2 = solver.synth_fun("max2", std::array<TermVariable*, 2>{px, py}, th.int_sort());

        TermVariable* vx = solver.declare_sygus_var("vx", th.int_sort());
        TermVariable* vy = solver.declare_sygus_var("vy", th.int_sort());
        Term* app = th.term(max2, vx, vy);
        solver.add_constraint(th.term(smtlib::GEQ, std::array<Term*, 2>{app, vx}));
        solver.add_constraint(th.term(smtlib::GEQ, std::array<Term*, 2>{app, vy}));
        solver.add_constraint(th.mk_or(th.mk_eq(app, vx), th.mk_eq(app, vy)));

        SynthResult res = solver.check_synth();
        CHECK(res.status == SynthStatus::SOLUTION);
        CHECK(res.solutions.size() == 1);
        CHECK(res.solutions[0].name == "max2");
        CHECK(res.solutions[0].body != nullptr);
    }

    // max3 with standard CLIA grammar
    {
        Theory th(Logics::all_logic());
        SygusSolver solver(th, opts);
        TermVariable* px = th.create_term_variable("x", th.int_sort());
        TermVariable* py = th.create_term_variable("y", th.int_sort());
        TermVariable* pz = th.create_term_variable("z", th.int_sort());

        SygusGrammar g;
        g.formal_params = {px, py, pz};
        NtId nt_i = g.add_nonterminal("Start", th.int_sort());
        NtId nt_b = g.add_nonterminal("StartBool", th.bool_sort());
        g.start_nt = nt_i;
        g.add_rule(nt_i, GrammarRule::make_var(px));
        g.add_rule(nt_i, GrammarRule::make_var(py));
        g.add_rule(nt_i, GrammarRule::make_var(pz));
        g.add_rule(nt_i, GrammarRule::make_constant(th.numeral(0, th.int_sort())));
        g.add_rule(nt_i, GrammarRule::make_constant(th.numeral(1, th.int_sort())));
        g.add_rule(nt_i, GrammarRule::make_op(smtlib::PLUS, {nt_i, nt_i}));
        g.add_rule(nt_i, GrammarRule::make_op(smtlib::MINUS, {nt_i, nt_i}));
        g.add_rule(nt_i, GrammarRule::make_op(smtlib::ITE, {nt_b, nt_i, nt_i}));
        g.add_rule(nt_b, GrammarRule::make_op(smtlib::AND, {nt_b, nt_b}));
        g.add_rule(nt_b, GrammarRule::make_op(smtlib::OR, {nt_b, nt_b}));
        g.add_rule(nt_b, GrammarRule::make_op(smtlib::NOT, {nt_b}));
        g.add_rule(nt_b, GrammarRule::make_op(smtlib::LEQ, {nt_i, nt_i}));
        g.add_rule(nt_b, GrammarRule::make_op(smtlib::EQUALS, {nt_i, nt_i}));
        g.add_rule(nt_b, GrammarRule::make_op(smtlib::GEQ, {nt_i, nt_i}));

        FunctionSymbol* max3 = solver.synth_fun(
            "max3", std::array<TermVariable*, 3>{px, py, pz}, th.int_sort(), &g);
        TermVariable* vx = solver.declare_sygus_var("vx", th.int_sort());
        TermVariable* vy = solver.declare_sygus_var("vy", th.int_sort());
        TermVariable* vz = solver.declare_sygus_var("vz", th.int_sort());
        Term* app = th.term(max3, vx, vy, vz);
        solver.add_constraint(th.term(smtlib::GEQ, std::array<Term*, 2>{app, vx}));
        solver.add_constraint(th.term(smtlib::GEQ, std::array<Term*, 2>{app, vy}));
        solver.add_constraint(th.term(smtlib::GEQ, std::array<Term*, 2>{app, vz}));
        solver.add_constraint(th.mk_or(std::array<Term*, 3>{
            th.mk_eq(app, vx), th.mk_eq(app, vy), th.mk_eq(app, vz)}));

        SynthResult res = solver.check_synth();
        CHECK(res.status == SynthStatus::SOLUTION);
        CHECK(res.solutions.size() == 1);
        CHECK(SygusSolver::term_matches_grammar(th, g, res.solutions[0].body));
    }
}

// =========================================================================
// 2. Linear 2*x + 3 with AnyConstant Repair (both QF bilinear & EF threshold)
// =========================================================================

void test_any_constant_repair() {
    helix_test::SilentLogger log;
    OptionMap opts = make_sygus_opts(log, true);
    opts.set(smtlib::SYGUS_SI, false); // Exercise CegisEngine's AnyConstant repair directly.

    // Bilinear skeleton (+ (* c_0 x) c_1) solving f(x) = 2*x + 3 with NO literal 2 or 3 in grammar!
    {
        Theory th(Logics::all_logic());
        SygusSolver solver(th, opts);
        TermVariable* px = th.create_term_variable("x", th.int_sort());

        SygusGrammar g;
        g.formal_params = {px};
        NtId nt_i = g.add_nonterminal("Start", th.int_sort());
        NtId nt_c = g.add_nonterminal("Const", th.int_sort());
        g.start_nt = nt_i;
        g.add_rule(nt_c, GrammarRule::make_any_constant());
        g.add_rule(nt_i, GrammarRule::make_var(px));
        g.add_rule(nt_i, GrammarRule::make_op(smtlib::PLUS, {nt_i, nt_c}));
        g.add_rule(nt_i, GrammarRule::make_op(smtlib::MUL, {nt_c, nt_i}));

        FunctionSymbol* f = solver.synth_fun("f", std::array<TermVariable*, 1>{px}, th.int_sort(), &g);
        TermVariable* vx = solver.declare_sygus_var("vx", th.int_sort());
        Term* rhs = th.term(smtlib::PLUS, std::array<Term*, 2>{
            th.term(smtlib::MUL, std::array<Term*, 2>{th.numeral(2, th.int_sort()), vx}),
            th.numeral(3, th.int_sort())});
        solver.add_constraint(th.mk_eq(th.term(f, vx), rhs));

        SynthResult res = solver.check_synth();
        CHECK(res.status == SynthStatus::SOLUTION);
        CHECK(res.solutions.size() == 1);
        CHECK(SygusSolver::term_matches_grammar(th, g, res.solutions[0].body));
        CHECK(solver.last_cegis_stats().repair_successes >= 1);
    }

    // Inequality threshold constant with assume (x >= 0 => f(x) >= 100 /\ f(x) <= x + 100)
    {
        Theory th(Logics::all_logic());
        SygusSolver solver(th, opts);
        TermVariable* px = th.create_term_variable("x", th.int_sort());

        SygusGrammar g;
        g.formal_params = {px};
        NtId nt_i = g.add_nonterminal("Start", th.int_sort());
        NtId nt_c = g.add_nonterminal("Const", th.int_sort());
        g.start_nt = nt_i;
        g.add_rule(nt_c, GrammarRule::make_any_constant());
        g.add_rule(nt_i, GrammarRule::make_var(px));
        g.add_rule(nt_i, GrammarRule::make_op(smtlib::PLUS, {nt_i, nt_c}));

        FunctionSymbol* f = solver.synth_fun("f", std::array<TermVariable*, 1>{px}, th.int_sort(), &g);
        TermVariable* vx = solver.declare_sygus_var("vx", th.int_sort());
        solver.add_assume(th.term(smtlib::GEQ, std::array<Term*, 2>{vx, th.numeral(0, th.int_sort())}));
        solver.add_constraint(th.term(smtlib::GEQ, std::array<Term*, 2>{
            th.term(f, vx), th.numeral(100, th.int_sort())}));
        solver.add_constraint(th.term(smtlib::LEQ, std::array<Term*, 2>{
            th.term(f, vx), th.term(smtlib::PLUS, std::array<Term*, 2>{vx, th.numeral(100, th.int_sort())})}));

        SynthResult res = solver.check_synth();
        CHECK(res.status == SynthStatus::SOLUTION);
        CHECK(res.solutions.size() == 1);
    }
}

// =========================================================================
// 3. BitVector Bitwise Synthesis
// =========================================================================

void test_bv_synthesis() {
    helix_test::SilentLogger log;
    OptionMap opts = make_sygus_opts(log, true);
    Theory th(Logics::all_logic());
    SygusSolver solver(th, opts);

    Sort* bv8 = th.get_bitvec_sort(8);
    TermVariable* px = th.create_term_variable("x", bv8);
    TermVariable* py = th.create_term_variable("y", bv8);

    // Synthesize clear-lowest-set-bit: f(x) = bvand(x, bvsub(x, 1))
    SygusGrammar g;
    g.formal_params = {px};
    NtId nt = g.add_nonterminal("Start", bv8);
    g.start_nt = nt;
    g.add_rule(nt, GrammarRule::make_var(px));
    g.add_rule(nt, GrammarRule::make_constant(th.bitvec_const(BigInt(0), 8)));
    g.add_rule(nt, GrammarRule::make_constant(th.bitvec_const(BigInt(1), 8)));
    g.add_rule(nt, GrammarRule::make_op(smtlib::BVAND, {nt, nt}));
    g.add_rule(nt, GrammarRule::make_op(smtlib::BVOR, {nt, nt}));
    g.add_rule(nt, GrammarRule::make_op(smtlib::BVXOR, {nt, nt}));
    g.add_rule(nt, GrammarRule::make_op(smtlib::BVADD, {nt, nt}));
    g.add_rule(nt, GrammarRule::make_op(smtlib::BVSUB, {nt, nt}));
    g.add_rule(nt, GrammarRule::make_op(smtlib::BVNOT, {nt}));

    FunctionSymbol* f = solver.synth_fun("clear_lsb", std::array<TermVariable*, 1>{px}, bv8, &g);
    TermVariable* vx = solver.declare_sygus_var("vx", bv8);
    Term* spec = th.term(smtlib::BVAND, std::array<Term*, 2>{
        vx, th.term(smtlib::BVSUB, std::array<Term*, 2>{vx, th.bitvec_const(BigInt(1), 8)})});
    solver.add_constraint(th.mk_eq(th.term(f, vx), spec));

    SynthResult res = solver.check_synth();
    CHECK(res.status == SynthStatus::SOLUTION);
    CHECK(res.solutions.size() == 1);
    (void)py;
}

// =========================================================================
// 4. String Synthesis
// =========================================================================

void test_string_synthesis() {
    helix_test::SilentLogger log;
    OptionMap opts = make_sygus_opts(log, true);
    Theory th(Logics::all_logic());
    SygusSolver solver(th, opts);

    Sort* str_s = th.get_string_sort();
    TermVariable* ps = th.create_term_variable("s", str_s);

    SygusGrammar g;
    g.formal_params = {ps};
    NtId nt = g.add_nonterminal("Start", str_s);
    g.start_nt = nt;
    g.add_rule(nt, GrammarRule::make_var(ps));
    g.add_rule(nt, GrammarRule::make_constant(th.string_lit("")));
    g.add_rule(nt, GrammarRule::make_constant(th.string_lit("!")));
    g.add_rule(nt, GrammarRule::make_op(smtlib::STR_CONCAT, {nt, nt}));

    FunctionSymbol* f = solver.synth_fun("exclaim", std::array<TermVariable*, 1>{ps}, str_s, &g);
    TermVariable* vs = solver.declare_sygus_var("vs", str_s);
    Term* target = th.term(smtlib::STR_CONCAT, std::array<Term*, 2>{vs, th.string_lit("!")});
    solver.add_constraint(th.mk_eq(th.term(f, vs), target));

    SynthResult res = solver.check_synth();
    CHECK(res.status == SynthStatus::SOLUTION);
    CHECK(res.solutions.size() == 1);
    CHECK(SygusSolver::term_matches_grammar(th, g, res.solutions[0].body));
}

// =========================================================================
// 5. Datatype and Bool Synthesis
// =========================================================================

void test_datatype_and_bool_synthesis() {
    helix_test::SilentLogger log;
    OptionMap opts = make_sygus_opts(log, true);

    // Bool synthesis: XOR from {and, or, not}
    {
        Theory th(Logics::all_logic());
        SygusSolver solver(th, opts);
        TermVariable* pa = th.create_term_variable("a", th.bool_sort());
        TermVariable* pb = th.create_term_variable("b", th.bool_sort());
        FunctionSymbol* f = solver.synth_fun(
            "my_xor", std::array<TermVariable*, 2>{pa, pb}, th.bool_sort());
        TermVariable* va = solver.declare_sygus_var("va", th.bool_sort());
        TermVariable* vb = solver.declare_sygus_var("vb", th.bool_sort());
        solver.add_constraint(th.mk_eq(th.term(f, va, vb), th.mk_xor(va, vb)));

        SynthResult res = solver.check_synth();
        CHECK(res.status == SynthStatus::SOLUTION);
        CHECK(res.solutions.size() == 1);
    }

    // Datatype synthesis: swap(Pair) -> mk_pair(snd(p), fst(p))
    {
        Theory th(Logics::all_logic());
        SortSymbol* pair_sym = th.declare_datatype_symbol("Pair", 0);
        th.register_datatype_constructors(
            pair_sym, {},
            {DataTypeConstructor{"mk_pair", {"fst", "snd"},
                                 {th.int_sort(), th.int_sort()}, nullptr, {}, nullptr}});
        Sort* pair_s = th.get_sort(pair_sym, {}, {});

        SygusSolver solver(th, opts);
        TermVariable* pp = th.create_term_variable("p", pair_s);

        SygusGrammar g;
        g.formal_params = {pp};
        NtId nt_p = g.add_nonterminal("P", pair_s);
        NtId nt_i = g.add_nonterminal("I", th.int_sort());
        g.start_nt = nt_p;
        g.add_rule(nt_p, GrammarRule::make_var(pp));
        g.add_rule(nt_p, GrammarRule::make_op("mk_pair", {nt_i, nt_i}));
        g.add_rule(nt_i, GrammarRule::make_op("fst", {nt_p}));
        g.add_rule(nt_i, GrammarRule::make_op("snd", {nt_p}));

        FunctionSymbol* sw = solver.synth_fun("swap", std::array<TermVariable*, 1>{pp}, pair_s, &g);
        TermVariable* vp = solver.declare_sygus_var("vp", pair_s);
        Term* app = th.term(sw, vp);
        solver.add_constraint(th.mk_eq(th.term("fst", std::array<Term*, 1>{app}),
                                       th.term("snd", std::array<Term*, 1>{vp})));
        solver.add_constraint(th.mk_eq(th.term("snd", std::array<Term*, 1>{app}),
                                       th.term("fst", std::array<Term*, 1>{vp})));

        SynthResult res = solver.check_synth();
        CHECK(res.status == SynthStatus::SOLUTION);
        CHECK(res.solutions.size() == 1);
        CHECK(SygusSolver::term_matches_grammar(th, g, res.solutions[0].body));
    }
}

// =========================================================================
// 6. Multi-Function Synthesis (coupled linear & nested f(g(x)) = x)
// =========================================================================

void test_multi_function_synthesis() {
    helix_test::SilentLogger log;
    OptionMap opts = make_sygus_opts(log, true);

    // Coupled: f(x) + g(x) = 2x + 1 /\ f(x) - g(x) = 1  =>  f(x) = x + 1, g(x) = x
    {
        Theory th(Logics::all_logic());
        SygusSolver solver(th, opts);
        TermVariable* px = th.create_term_variable("x", th.int_sort());

        SygusGrammar g;
        g.formal_params = {px};
        NtId nt = g.add_nonterminal("Start", th.int_sort());
        g.start_nt = nt;
        g.add_rule(nt, GrammarRule::make_var(px));
        g.add_rule(nt, GrammarRule::make_constant(th.numeral(0, th.int_sort())));
        g.add_rule(nt, GrammarRule::make_constant(th.numeral(1, th.int_sort())));
        g.add_rule(nt, GrammarRule::make_op(smtlib::PLUS, {nt, nt}));
        g.add_rule(nt, GrammarRule::make_op(smtlib::MINUS, {nt, nt}));

        FunctionSymbol* f = solver.synth_fun("f", std::array<TermVariable*, 1>{px}, th.int_sort(), &g);
        FunctionSymbol* gf = solver.synth_fun("g", std::array<TermVariable*, 1>{px}, th.int_sort(), &g);
        TermVariable* vx = solver.declare_sygus_var("vx", th.int_sort());
        Term* fx = th.term(f, vx);
        Term* gx = th.term(gf, vx);

        Term* two_x_p1 = th.term(smtlib::PLUS, std::array<Term*, 3>{vx, vx, th.numeral(1, th.int_sort())});
        solver.add_constraint(th.mk_eq(th.term(smtlib::PLUS, std::array<Term*, 2>{fx, gx}), two_x_p1));
        solver.add_constraint(th.mk_eq(th.term(smtlib::MINUS, std::array<Term*, 2>{fx, gx}),
                                       th.numeral(1, th.int_sort())));

        SynthResult res = solver.check_synth();
        CHECK(res.status == SynthStatus::SOLUTION);
        CHECK(res.solutions.size() == 2);
    }

    // Nested coupled: f(g(x)) = x /\ g(x) != x  =>  e.g., g(x) = x + 1, f(x) = x - 1
    {
        Theory th(Logics::all_logic());
        SygusSolver solver(th, opts);
        TermVariable* px = th.create_term_variable("x", th.int_sort());

        SygusGrammar g;
        g.formal_params = {px};
        NtId nt = g.add_nonterminal("Start", th.int_sort());
        g.start_nt = nt;
        g.add_rule(nt, GrammarRule::make_var(px));
        g.add_rule(nt, GrammarRule::make_constant(th.numeral(1, th.int_sort())));
        g.add_rule(nt, GrammarRule::make_op(smtlib::PLUS, {nt, nt}));
        g.add_rule(nt, GrammarRule::make_op(smtlib::MINUS, {nt, nt}));

        FunctionSymbol* f = solver.synth_fun("f", std::array<TermVariable*, 1>{px}, th.int_sort(), &g);
        FunctionSymbol* gf = solver.synth_fun("g", std::array<TermVariable*, 1>{px}, th.int_sort(), &g);
        TermVariable* vx = solver.declare_sygus_var("vx", th.int_sort());
        Term* gx = th.term(gf, vx);
        solver.add_constraint(th.mk_eq(th.term(f, gx), vx));
        solver.add_constraint(th.mk_not(th.mk_eq(gx, vx)));

        SynthResult res = solver.check_synth();
        CHECK(res.status == SynthStatus::SOLUTION);
        CHECK(res.solutions.size() == 2);
    }
}

// =========================================================================
// 7. Finite-Grammar NO_SOLUTION & Restricted Syntax Preservation
// =========================================================================

void test_finite_infeasible_and_syntax_preservation() {
    helix_test::SilentLogger log;
    OptionMap opts = make_sygus_opts(log, true);

    // Finite grammar {0, 1} cannot satisfy f(x) = x + 5 -> NO_SOLUTION
    {
        Theory th(Logics::all_logic());
        SygusSolver solver(th, opts);
        TermVariable* px = th.create_term_variable("x", th.int_sort());

        SygusGrammar g;
        g.formal_params = {px};
        NtId nt = g.add_nonterminal("Start", th.int_sort());
        g.start_nt = nt;
        g.add_rule(nt, GrammarRule::make_constant(th.numeral(0, th.int_sort())));
        g.add_rule(nt, GrammarRule::make_constant(th.numeral(1, th.int_sort())));

        FunctionSymbol* f = solver.synth_fun("f", std::array<TermVariable*, 1>{px}, th.int_sort(), &g);
        TermVariable* vx = solver.declare_sygus_var("vx", th.int_sort());
        solver.add_constraint(th.mk_eq(
            th.term(f, vx),
            th.term(smtlib::PLUS, std::array<Term*, 2>{vx, th.numeral(5, th.int_sort())})));

        SynthResult res = solver.check_synth();
        CHECK(res.status == SynthStatus::NO_SOLUTION);
    }

    // Grammar (Start Int (x (+ Start Start))) forbids `*` and `2`:
    // solution for f(x) = 2*x MUST be `(+ x x)`, NOT `(* 2 x)`!
    {
        Theory th(Logics::all_logic());
        SygusSolver solver(th, opts);
        TermVariable* px = th.create_term_variable("x", th.int_sort());

        SygusGrammar g;
        g.formal_params = {px};
        NtId nt = g.add_nonterminal("Start", th.int_sort());
        g.start_nt = nt;
        g.add_rule(nt, GrammarRule::make_var(px));
        g.add_rule(nt, GrammarRule::make_op(smtlib::PLUS, {nt, nt}));

        FunctionSymbol* f = solver.synth_fun("dbl", std::array<TermVariable*, 1>{px}, th.int_sort(), &g);
        TermVariable* vx = solver.declare_sygus_var("vx", th.int_sort());
        solver.add_constraint(th.mk_eq(
            th.term(f, vx),
            th.term(smtlib::MUL, std::array<Term*, 2>{th.numeral(2, th.int_sort()), vx})));

        SynthResult res = solver.check_synth();
        CHECK(res.status == SynthStatus::SOLUTION);
        CHECK(res.solutions.size() == 1);
        CHECK(SygusSolver::term_matches_grammar(th, g, res.solutions[0].body));
        CHECK(res.solutions[0].body == th.term(smtlib::PLUS, std::array<Term*, 2>{px, px}));
    }

    // Soundness: finite grammar capped by :sygus-max-size MUST return UNKNOWN, not NO_SOLUTION.
    {
        Theory th(Logics::all_logic());
        OptionMap cap_opts = make_sygus_opts(log, true);
        cap_opts.set(smtlib::SYGUS_MAX_SIZE, int64_t{2});
        SygusSolver solver(th, cap_opts);
        TermVariable* px = th.create_term_variable("x", th.int_sort());

        // Finite acyclic grammar: Start -> x | (+ Leaf Leaf), Leaf -> x | 1.
        // Feasible solution `(+ x 1)` has size 3, cut off by max_size = 2.
        SygusGrammar g;
        g.formal_params = {px};
        NtId nt_s = g.add_nonterminal("Start", th.int_sort());
        NtId nt_l = g.add_nonterminal("Leaf", th.int_sort());
        g.start_nt = nt_s;
        g.add_rule(nt_s, GrammarRule::make_var(px));
        g.add_rule(nt_s, GrammarRule::make_op(smtlib::PLUS, {nt_l, nt_l}));
        g.add_rule(nt_l, GrammarRule::make_var(px));
        g.add_rule(nt_l, GrammarRule::make_constant(th.numeral(1, th.int_sort())));
        CHECK(g.is_finite());

        FunctionSymbol* f = solver.synth_fun("f", std::array<TermVariable*, 1>{px}, th.int_sort(), &g);
        TermVariable* vx = solver.declare_sygus_var("vx", th.int_sort());
        solver.add_constraint(th.mk_eq(
            th.term(f, vx),
            th.term(smtlib::PLUS, std::array<Term*, 2>{vx, th.numeral(1, th.int_sort())})));

        SynthResult res = solver.check_synth();
        CHECK(res.status == SynthStatus::UNKNOWN);
    }

    // Soundness: multi-function finite grammar capped by :sygus-max-size MUST return UNKNOWN.
    {
        Theory th(Logics::all_logic());
        OptionMap cap_opts = make_sygus_opts(log, true);
        cap_opts.set(smtlib::SYGUS_MAX_SIZE, int64_t{2});
        SygusSolver solver(th, cap_opts);
        TermVariable* px = th.create_term_variable("x", th.int_sort());

        SygusGrammar g;
        g.formal_params = {px};
        NtId nt_s = g.add_nonterminal("Start", th.int_sort());
        NtId nt_l = g.add_nonterminal("Leaf", th.int_sort());
        g.start_nt = nt_s;
        g.add_rule(nt_s, GrammarRule::make_var(px));
        g.add_rule(nt_s, GrammarRule::make_op(smtlib::PLUS, {nt_l, nt_l}));
        g.add_rule(nt_l, GrammarRule::make_var(px));
        g.add_rule(nt_l, GrammarRule::make_constant(th.numeral(1, th.int_sort())));

        FunctionSymbol* f = solver.synth_fun("f", std::array<TermVariable*, 1>{px}, th.int_sort(), &g);
        FunctionSymbol* h = solver.synth_fun("h", std::array<TermVariable*, 1>{px}, th.int_sort(), &g);
        TermVariable* vx = solver.declare_sygus_var("vx", th.int_sort());
        solver.add_constraint(th.mk_eq(
            th.term(smtlib::PLUS, std::array<Term*, 2>{th.term(f, vx), th.term(h, vx)}),
            th.term(smtlib::PLUS, std::array<Term*, 2>{
                                      th.term(smtlib::MUL, std::array<Term*, 2>{th.numeral(2, th.int_sort()), vx}),
                                      th.numeral(2, th.int_sort())})));

        SynthResult res = solver.check_synth();
        CHECK(res.status == SynthStatus::UNKNOWN);
    }

    // Soundness: acyclic 4-hole AnyConstant skeleton (>3 holes skipped) MUST return UNKNOWN in CegisEngine.
    {
        Theory th(Logics::all_logic());
        OptionMap fast_opts = opts;
        fast_opts.set(smtlib::OPT_SYGUS_ENUM, std::string("fast"));
        SygusSolver solver(th, fast_opts);
        TermVariable* px = th.create_term_variable("x", th.int_sort());

        SygusGrammar g;
        g.formal_params = {px};
        NtId nt_s = g.add_nonterminal("Start", th.int_sort());
        NtId nt_p = g.add_nonterminal("Pair", th.int_sort());
        NtId nt_c = g.add_nonterminal("C", th.int_sort());
        g.start_nt = nt_s;
        g.add_rule(nt_s, GrammarRule::make_op(smtlib::PLUS, {nt_p, nt_p}));
        g.add_rule(nt_p, GrammarRule::make_op(smtlib::PLUS, {nt_c, nt_c}));
        g.add_rule(nt_c, GrammarRule::make_any_constant());

        FunctionSymbol* f = solver.synth_fun("f4", std::array<TermVariable*, 1>{px}, th.int_sort(), &g);
        TermVariable* vx = solver.declare_sygus_var("vx", th.int_sort());
        solver.add_constraint(th.mk_eq(th.term(f, vx), th.numeral(42, th.int_sort())));

        SynthResult res = solver.check_synth();
        CHECK(res.status == SynthStatus::UNKNOWN);
    }

    // Soundness: multi-function 2+2 = 4-hole AnyConstant tuple MUST return UNKNOWN in CegisEngine.
    {
        Theory th(Logics::all_logic());
        OptionMap fast_opts = opts;
        fast_opts.set(smtlib::OPT_SYGUS_ENUM, std::string("fast"));
        SygusSolver solver(th, fast_opts);
        TermVariable* px = th.create_term_variable("x", th.int_sort());

        SygusGrammar g;
        g.formal_params = {px};
        NtId nt_s = g.add_nonterminal("Start", th.int_sort());
        NtId nt_c = g.add_nonterminal("C", th.int_sort());
        g.start_nt = nt_s;
        g.add_rule(nt_s, GrammarRule::make_op(smtlib::PLUS, {nt_c, nt_c}));
        g.add_rule(nt_c, GrammarRule::make_any_constant());

        FunctionSymbol* f1 = solver.synth_fun("f1", std::array<TermVariable*, 1>{px}, th.int_sort(), &g);
        FunctionSymbol* f2 = solver.synth_fun("f2", std::array<TermVariable*, 1>{px}, th.int_sort(), &g);
        TermVariable* vx = solver.declare_sygus_var("vx", th.int_sort());
        solver.add_constraint(th.mk_eq(
            th.term(smtlib::PLUS, std::array<Term*, 2>{th.term(f1, vx), th.term(f2, vx)}),
            th.numeral(10, th.int_sort())));

        SynthResult res = solver.check_synth();
        CHECK(res.status == SynthStatus::UNKNOWN);
    }
}

// =========================================================================
// 8. check-synth-next Distinct Solutions
// =========================================================================

void test_check_synth_next() {
    helix_test::SilentLogger log;
    OptionMap opts = make_sygus_opts(log, true);
    Theory th(Logics::all_logic());
    SygusSolver solver(th, opts);

    TermVariable* px = th.create_term_variable("x", th.int_sort());
    SygusGrammar g;
    g.formal_params = {px};
    NtId nt = g.add_nonterminal("Start", th.int_sort());
    g.start_nt = nt;
    g.add_rule(nt, GrammarRule::make_var(px));
    g.add_rule(nt, GrammarRule::make_constant(th.numeral(1, th.int_sort())));
    g.add_rule(nt, GrammarRule::make_op(smtlib::PLUS, {nt, nt}));

    FunctionSymbol* f = solver.synth_fun("f", std::array<TermVariable*, 1>{px}, th.int_sort(), &g);
    TermVariable* vx = solver.declare_sygus_var("vx", th.int_sort());
    solver.add_constraint(th.term(smtlib::GEQ, std::array<Term*, 2>{th.term(f, vx), vx}));

    SynthResult r1 = solver.check_synth();
    CHECK(r1.status == SynthStatus::SOLUTION);
    SynthResult r2 = solver.check_synth_next();
    CHECK(r2.status == SynthStatus::SOLUTION);
    SynthResult r3 = solver.check_synth_next();
    CHECK(r3.status == SynthStatus::SOLUTION);

    // All three solutions must be pairwise semantically distinct!
    SygusEvaluator ev(th);
    SamplePoint pt0 = {ConcreteValue::from_int(0)};
    SamplePoint pt1 = {ConcreteValue::from_int(5)};
    std::vector<TermVariable*> fp = {px};
    auto eval_pair = [&](Term* b) {
        return std::make_pair(ev.eval_point(b, pt0, fp), ev.eval_point(b, pt1, fp));
    };
    auto p1 = eval_pair(r1.solutions[0].body);
    auto p2 = eval_pair(r2.solutions[0].body);
    auto p3 = eval_pair(r3.solutions[0].body);
    CHECK(p1 != p2);
    CHECK(p1 != p3);
    CHECK(p2 != p3);
}

// =========================================================================
// 9. inv-constraint CHC Thin Bridge (feasible, infeasible, restricted)
// =========================================================================

void test_inv_constraint_chc_bridge() {
    helix_test::SilentLogger log;
    OptionMap opts = make_sygus_opts(log, true);

    // 9a. Unrestricted feasible loop invariant: x=0 /\ y=0; x'=x+1 /\ y'=y+1; post: x=y
    {
        Theory th(Logics::all_logic());
        SygusSolver solver(th, opts);

        TermVariable* x = th.create_term_variable("x", th.int_sort());
        TermVariable* y = th.create_term_variable("y", th.int_sort());
        TermVariable* xp = th.create_term_variable("x!", th.int_sort());
        TermVariable* yp = th.create_term_variable("y!", th.int_sort());
        Term* zero = th.numeral(0, th.int_sort());
        Term* one = th.numeral(1, th.int_sort());

        FunctionSymbol* pre = th.define_fun(
            "pre", std::array<TermVariable*, 2>{x, y}, th.bool_sort(),
            th.mk_and(th.mk_eq(x, zero), th.mk_eq(y, zero)));
        FunctionSymbol* trans = th.define_fun(
            "trans", std::array<TermVariable*, 4>{x, y, xp, yp}, th.bool_sort(),
            th.mk_and(th.mk_eq(xp, th.term(smtlib::PLUS, std::array<Term*, 2>{x, one})),
                      th.mk_eq(yp, th.term(smtlib::PLUS, std::array<Term*, 2>{y, one}))));
        FunctionSymbol* post = th.define_fun(
            "post", std::array<TermVariable*, 2>{x, y}, th.bool_sort(),
            th.mk_eq(x, y));

        FunctionSymbol* inv = solver.synth_inv("inv", std::array<TermVariable*, 2>{x, y});
        solver.add_inv_constraint(inv, pre, trans, post);

        SynthResult res = solver.check_synth();
        CHECK(res.status == SynthStatus::SOLUTION);
        CHECK(res.solutions.size() == 1);
        CHECK(res.solutions[0].name == "inv");
        CHECK(res.solutions[0].ret_sort->is_bool_sort());
    }

    // 9b. Unrestricted infeasible inv-constraint: x=0; x'=x+1; post: x < 3 (reachable x=3!)
    {
        Theory th(Logics::all_logic());
        SygusSolver solver(th, opts);

        TermVariable* x = th.create_term_variable("x", th.int_sort());
        TermVariable* xp = th.create_term_variable("x!", th.int_sort());
        Term* zero = th.numeral(0, th.int_sort());
        Term* one = th.numeral(1, th.int_sort());
        Term* three = th.numeral(3, th.int_sort());

        FunctionSymbol* pre = th.define_fun(
            "pre", std::array<TermVariable*, 1>{x}, th.bool_sort(), th.mk_eq(x, zero));
        FunctionSymbol* trans = th.define_fun(
            "trans", std::array<TermVariable*, 2>{x, xp}, th.bool_sort(),
            th.mk_eq(xp, th.term(smtlib::PLUS, std::array<Term*, 2>{x, one})));
        FunctionSymbol* post = th.define_fun(
            "post", std::array<TermVariable*, 1>{x}, th.bool_sort(),
            th.term(smtlib::LT, std::array<Term*, 2>{x, three}));

        FunctionSymbol* inv = solver.synth_inv("inv", std::array<TermVariable*, 1>{x});
        solver.add_inv_constraint(inv, pre, trans, post);

        SynthResult res = solver.check_synth();
        CHECK(res.status == SynthStatus::NO_SOLUTION);
    }

    // 9c. Restricted-grammar inv-constraint (infeasible caught early by CHC, and feasible matched/CEGIS)
    {
        Theory th(Logics::all_logic());
        SygusSolver solver(th, opts);

        TermVariable* x = th.create_term_variable("x", th.int_sort());
        TermVariable* xp = th.create_term_variable("x!", th.int_sort());
        Term* zero = th.numeral(0, th.int_sort());
        Term* one = th.numeral(1, th.int_sort());

        FunctionSymbol* pre = th.define_fun(
            "pre", std::array<TermVariable*, 1>{x}, th.bool_sort(), th.mk_eq(x, zero));
        FunctionSymbol* trans = th.define_fun(
            "trans", std::array<TermVariable*, 2>{x, xp}, th.bool_sort(),
            th.mk_eq(xp, th.term(smtlib::PLUS, std::array<Term*, 2>{x, one})));
        FunctionSymbol* post = th.define_fun(
            "post", std::array<TermVariable*, 1>{x}, th.bool_sort(),
            th.term(smtlib::GEQ, std::array<Term*, 2>{x, zero}));

        SygusGrammar g;
        g.formal_params = {x};
        NtId nt_b = g.add_nonterminal("B", th.bool_sort());
        NtId nt_i = g.add_nonterminal("I", th.int_sort());
        g.start_nt = nt_b;
        g.add_rule(nt_b, GrammarRule::make_op(smtlib::GEQ, {nt_i, nt_i}));
        g.add_rule(nt_b, GrammarRule::make_op(smtlib::LEQ, {nt_i, nt_i}));
        g.add_rule(nt_i, GrammarRule::make_var(x));
        g.add_rule(nt_i, GrammarRule::make_constant(zero));

        FunctionSymbol* inv = solver.synth_inv("inv", std::array<TermVariable*, 1>{x}, &g);
        solver.add_inv_constraint(inv, pre, trans, post);

        SynthResult res = solver.check_synth();
        CHECK(res.status == SynthStatus::SOLUTION);
        CHECK(res.solutions.size() == 1);
        CHECK(SygusSolver::term_matches_grammar(th, g, res.solutions[0].body));
    }

    // 9d. CHC bridge soundness: inv-constraint referencing an uncovered synth-fun `g`
    // MUST NOT produce a spurious UNSAT -> NO_SOLUTION from CHC; falls back to CEGIS and solves!
    {
        Theory th(Logics::all_logic());
        SygusSolver solver(th, opts);

        TermVariable* x = th.create_term_variable("x", th.int_sort());
        TermVariable* xp = th.create_term_variable("x!", th.int_sort());
        Term* zero = th.numeral(0, th.int_sort());
        Term* one = th.numeral(1, th.int_sort());

        SygusGrammar g_gram;
        g_gram.formal_params = {x};
        NtId nt_gi = g_gram.add_nonterminal("I", th.int_sort());
        g_gram.start_nt = nt_gi;
        g_gram.add_rule(nt_gi, GrammarRule::make_constant(zero));
        g_gram.add_rule(nt_gi, GrammarRule::make_constant(one));
        FunctionSymbol* g = solver.synth_fun("g", std::array<TermVariable*, 1>{x}, th.int_sort(), &g_gram);

        SygusGrammar inv_gram;
        inv_gram.formal_params = {x};
        NtId nt_b = inv_gram.add_nonterminal("B", th.bool_sort());
        NtId nt_i = inv_gram.add_nonterminal("I", th.int_sort());
        inv_gram.start_nt = nt_b;
        inv_gram.add_rule(nt_b, GrammarRule::make_op(smtlib::GEQ, {nt_i, nt_i}));
        inv_gram.add_rule(nt_i, GrammarRule::make_var(x));
        inv_gram.add_rule(nt_i, GrammarRule::make_constant(zero));
        FunctionSymbol* inv = solver.synth_inv("inv", std::array<TermVariable*, 1>{x}, &inv_gram);

        FunctionSymbol* pre = th.define_fun(
            "pre", std::array<TermVariable*, 1>{x}, th.bool_sort(), th.mk_eq(x, th.term(g, x)));
        FunctionSymbol* trans = th.define_fun(
            "trans", std::array<TermVariable*, 2>{x, xp}, th.bool_sort(),
            th.mk_eq(xp, th.term(smtlib::PLUS, std::array<Term*, 2>{x, one})));
        FunctionSymbol* post = th.define_fun(
            "post", std::array<TermVariable*, 1>{x}, th.bool_sort(),
            th.term(smtlib::GEQ, std::array<Term*, 2>{x, zero}));

        solver.add_inv_constraint(inv, pre, trans, post);

        SynthResult res = solver.check_synth();
        CHECK(res.status == SynthStatus::SOLUTION);
        CHECK(res.solutions.size() == 2);
    }
}

// =========================================================================
// 10. Independent Strict Verification & Push/Pop Scoping
// =========================================================================

void test_strict_verifier_and_push_pop() {
    helix_test::SilentLogger log;
    OptionMap opts = make_sygus_opts(log, true);
    Theory th(Logics::all_logic());

    TermVariable* px = th.create_term_variable("x", th.int_sort());
    FunctionSymbol* f = th.declare_fun("f", std::array<Sort*, 1>{th.int_sort()}, th.int_sort());
    TermVariable* vx = th.create_term_variable("vx", th.int_sort());

    SynthConjecture conj;
    SynthFunDecl d;
    d.name = "f";
    d.fn = f;
    d.params = {px};
    d.ret_sort = th.int_sort();
    conj.synth_funs.push_back(d);
    conj.vars = {vx};
    conj.constraints.push_back(th.mk_eq(
        th.term(f, vx),
        th.term(smtlib::PLUS, std::array<Term*, 2>{vx, th.numeral(1, th.int_sort())})));

    std::string err;
    Term* good = th.term(smtlib::PLUS, std::array<Term*, 2>{px, th.numeral(1, th.int_sort())});
    Term* bad = px;
    CHECK(SynthVerifier::verify_solution_strict(th, conj, std::array<Term*, 1>{good}, err));
    CHECK(!SynthVerifier::verify_solution_strict(th, conj, std::array<Term*, 1>{bad}, err));

    // Push/Pop on SygusSolver
    SygusSolver solver(th, opts);
    solver.push(1);
    FunctionSymbol* f2 = solver.synth_fun("f2", std::array<TermVariable*, 1>{px}, th.int_sort());
    solver.add_constraint(th.mk_eq(th.term(f2, vx), vx));
    CHECK(solver.synth_funs().size() == 1);
    SynthResult r = solver.check_synth();
    CHECK(r.status == SynthStatus::SOLUTION);
    solver.pop(1);
    CHECK(solver.synth_funs().empty());
    CHECK(solver.constraints().empty());
}

} // namespace

int run_sygus_core_tests() {
    test_clia_max2_and_max3();
    test_any_constant_repair();
    test_bv_synthesis();
    test_string_synthesis();
    test_datatype_and_bool_synthesis();
    test_multi_function_synthesis();
    test_finite_infeasible_and_syntax_preservation();
    test_check_synth_next();
    test_inv_constraint_chc_bridge();
    test_strict_verifier_and_push_pop();
    std::cout << "test_sygus_core: ALL PASSED\n";
    return 0;
}
