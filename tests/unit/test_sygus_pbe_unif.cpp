#include "logic/bigint.hpp"
#include "logic/logics.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/theory.hpp"
#include "option/option_map.hpp"
#include "sygus/sygus_eval.hpp"
#include "sygus/sygus_grammar.hpp"
#include "sygus/sygus_pbe.hpp"
#include "sygus/sygus_solver.hpp"
#include "sygus/sygus_unif.hpp"
#include "sygus/sygus_verifier.hpp"
#include "test_helpers.hpp"

#include <array>
#include <cmath>
#include <iostream>
#include <vector>

using namespace helix;
using namespace helix::sygus;

namespace {

OptionMap make_opts(helix_test::SilentLogger& log,
                    bool check_sol = true,
                    bool enable_pbe = true,
                    bool enable_unif = true) {
    OptionMap opts(log, false);
    opts.set(smtlib::CHECK_SYNTH_SOL, check_sol);
    opts.set(smtlib::SYGUS_PBE, enable_pbe);
    opts.set(smtlib::SYGUS_UNIF, enable_unif);
    return opts;
}

// =========================================================================
// 1. SubsumeTrie, Strategy Analysis, and Shannon Entropy Unit Tests
// =========================================================================

void test_unif_data_structures() {
    Theory th(Logics::all_logic());
    Term* t0 = th.numeral(0, th.int_sort());
    Term* t1 = th.numeral(1, th.int_sort());
    Term* t2 = th.numeral(2, th.int_sort());

    // SubsumeTrie dominance checks
    SubsumeTrie trie(4);
    ExampleBitSet m012(4, false);
    m012.set(0); m012.set(1); m012.set(2);
    ExampleBitSet m02(4, false);
    m02.set(0); m02.set(2);
    ExampleBitSet m23(4, false);
    m23.set(2); m23.set(3);

    CHECK(trie.insert_if_not_subsumed(m012, t0, 1));
    CHECK(trie.is_subsumed(m02));
    CHECK(!trie.insert_if_not_subsumed(m02, t1, 1)); // subsumed by m012
    CHECK(!trie.is_subsumed(m23));
    CHECK(trie.insert_if_not_subsumed(m23, t2, 1));
    CHECK(trie.size() == 2);
    CHECK(trie.find_covering_term(m02) == t0);
    CHECK(trie.find_covering_term(m23) == t2);

    // Shannon entropy checks
    ExampleBitSet all4(4, true);
    PointSeparator sep(th, trie, {});
    CHECK(std::abs(sep.subset_entropy(m02) - 0.0) < 1e-9); // single leaf covers m02
    CHECK(sep.subset_entropy(all4) > 0.5);                 // mixed coverage across 2 leaves

    // Strategy analysis on String ITE + str.++ grammar
    TermVariable* sx = th.create_term_variable("x", th.get_string_sort());
    SygusGrammar sg;
    sg.formal_params = {sx};
    NtId nt_s = sg.add_nonterminal("S", th.get_string_sort());
    NtId nt_b = sg.add_nonterminal("B", th.bool_sort());
    sg.start_nt = nt_s;
    sg.add_rule(nt_s, GrammarRule::make_var(sx));
    sg.add_rule(nt_s, GrammarRule::make_op(smtlib::STR_CONCAT, {nt_s, nt_s}));
    sg.add_rule(nt_s, GrammarRule::make_op(smtlib::ITE, {nt_b, nt_s, nt_s}));
    sg.add_rule(nt_b, GrammarRule::make_constant(th.true_term()));

    SygusUnifStrategy strat = SygusUnifStrategy::analyze(sg);
    CHECK(strat.has_ite);
    CHECK(strat.has_concat_prefix);
    CHECK(strat.has_concat_suffix);
    CHECK(strat.leaf_excluded_top_ops.count(smtlib::ITE) == 1);
    CHECK(strat.leaf_excluded_top_ops.count(smtlib::STR_CONCAT) == 1);
}

// =========================================================================
// 2. Contradictory I/O Examples -> Immediate NO_SOLUTION & Multi-Fun PBE
// =========================================================================

void test_pbe_contradictions_and_multifun() {
    helix_test::SilentLogger log;
    OptionMap opts = make_opts(log, true, true, true);

    // 2a. Contradictory Int I/O examples on infinite default grammar -> immediate NO_SOLUTION!
    {
        Theory th(Logics::all_logic());
        SygusSolver solver(th, opts);
        TermVariable* px = th.create_term_variable("x", th.int_sort());
        FunctionSymbol* f = solver.synth_fun("f", std::array<TermVariable*, 1>{px}, th.int_sort());

        solver.add_constraint(th.mk_eq(th.term(f, th.numeral(1, th.int_sort())),
                                       th.numeral(2, th.int_sort())));
        solver.add_constraint(th.mk_eq(th.term(f, th.numeral(1, th.int_sort())),
                                       th.numeral(3, th.int_sort())));

        SynthResult res = solver.check_synth();
        CHECK(res.status == SynthStatus::NO_SOLUTION);
    }

    // 2b. Contradictory String I/O examples -> immediate NO_SOLUTION!
    {
        Theory th(Logics::all_logic());
        SygusSolver solver(th, opts);
        TermVariable* px = th.create_term_variable("x", th.get_string_sort());
        FunctionSymbol* f =
            solver.synth_fun("f", std::array<TermVariable*, 1>{px}, th.get_string_sort());

        solver.add_constraint(th.mk_eq(th.term(f, th.string_lit("abc")), th.string_lit("x")));
        solver.add_constraint(th.mk_eq(th.term(f, th.string_lit("abc")), th.string_lit("y")));

        SynthResult res = solver.check_synth();
        CHECK(res.status == SynthStatus::NO_SOLUTION);
    }

    // 2c. Contradictory I/O WITH `(assume false)` MUST be vacuously satisfiable (NOT NO_SOLUTION)!
    {
        Theory th(Logics::all_logic());
        SygusSolver solver(th, opts);
        TermVariable* px = th.create_term_variable("x", th.int_sort());
        FunctionSymbol* f = solver.synth_fun("f", std::array<TermVariable*, 1>{px}, th.int_sort());

        solver.add_assume(th.false_term());
        solver.add_constraint(th.mk_eq(th.term(f, th.numeral(1, th.int_sort())),
                                       th.numeral(2, th.int_sort())));
        solver.add_constraint(th.mk_eq(th.term(f, th.numeral(1, th.int_sort())),
                                       th.numeral(3, th.int_sort())));

        SynthResult res = solver.check_synth();
        CHECK(res.status == SynthStatus::SOLUTION);
    }

    // 2d. Multi-function decoupled PBE + check-synth-next distinct solution
    {
        Theory th(Logics::all_logic());
        SygusSolver solver(th, opts);
        TermVariable* px = th.create_term_variable("x", th.int_sort());

        SygusGrammar g;
        g.formal_params = {px};
        NtId nt_i = g.add_nonterminal("I", th.int_sort());
        g.start_nt = nt_i;
        g.add_rule(nt_i, GrammarRule::make_var(px));
        g.add_rule(nt_i, GrammarRule::make_constant(th.numeral(0, th.int_sort())));
        g.add_rule(nt_i, GrammarRule::make_constant(th.numeral(1, th.int_sort())));
        g.add_rule(nt_i, GrammarRule::make_op(smtlib::PLUS, {nt_i, nt_i}));
        g.add_rule(nt_i, GrammarRule::make_op(smtlib::MINUS, {nt_i, nt_i}));

        FunctionSymbol* f = solver.synth_fun("f", std::array<TermVariable*, 1>{px}, th.int_sort(), &g);
        FunctionSymbol* h = solver.synth_fun("h", std::array<TermVariable*, 1>{px}, th.int_sort(), &g);

        // 1 example for f (`f(1) = 2`, allowing distinct solutions like `(+ x 1)`, `(+ 1 1)`, `(+ x x)`)
        // and 2 examples for h (`h(1) = 0`, `h(5) = 4` -> `(- x 1)`).
        solver.add_constraint(th.mk_eq(th.term(f, th.numeral(1, th.int_sort())), th.numeral(2, th.int_sort())));
        solver.add_constraint(th.mk_eq(th.term(h, th.numeral(1, th.int_sort())), th.numeral(0, th.int_sort())));
        solver.add_constraint(th.mk_eq(th.term(h, th.numeral(5, th.int_sort())), th.numeral(4, th.int_sort())));

        SynthResult r1 = solver.check_synth();
        CHECK(r1.status == SynthStatus::SOLUTION);
        CHECK(r1.solutions.size() == 2);

        // check-synth-next must still yield a distinct next solution cleanly
        SynthResult r2 = solver.check_synth_next();
        CHECK(r2.status == SynthStatus::SOLUTION);
        CHECK(r2.solutions.size() == 2);
    }
}

// =========================================================================
// 3. PBE-Strings (FlashFill-Style Prefix/Suffix/Concat/ITE Transformations)
// =========================================================================

SygusGrammar build_flashfill_string_grammar(Theory& th,
                                            TermVariable* px,
                                            const std::vector<std::string>& str_consts,
                                            bool include_ite) {
    Sort* s_str = th.get_string_sort();
    Sort* s_int = th.int_sort();
    Sort* s_bool = th.bool_sort();

    SygusGrammar g;
    g.formal_params = {px};
    NtId nt_s = g.add_nonterminal("S", s_str);
    NtId nt_i = g.add_nonterminal("I", s_int);
    NtId nt_b = include_ite ? g.add_nonterminal("B", s_bool) : kInvalidNt;
    g.start_nt = nt_s;

    g.add_rule(nt_s, GrammarRule::make_var(px));
    for (const auto& sc : str_consts) {
        g.add_rule(nt_s, GrammarRule::make_constant(th.string_lit(sc)));
    }
    g.add_rule(nt_s, GrammarRule::make_op(smtlib::STR_CONCAT, {nt_s, nt_s}));
    g.add_rule(nt_s, GrammarRule::make_op(smtlib::STR_AT, {nt_s, nt_i}));
    g.add_rule(nt_s, GrammarRule::make_op(smtlib::STR_SUBSTR, {nt_s, nt_i, nt_i}));
    g.add_rule(nt_s, GrammarRule::make_op(smtlib::STR_REPLACE, {nt_s, nt_s, nt_s}));
    if (include_ite) {
        g.add_rule(nt_s, GrammarRule::make_op(smtlib::ITE, {nt_b, nt_s, nt_s}));
    }

    g.add_rule(nt_i, GrammarRule::make_constant(th.numeral(0, s_int)));
    g.add_rule(nt_i, GrammarRule::make_constant(th.numeral(1, s_int)));
    g.add_rule(nt_i, GrammarRule::make_op(smtlib::PLUS, {nt_i, nt_i}));
    g.add_rule(nt_i, GrammarRule::make_op(smtlib::MINUS, {nt_i, nt_i}));
    g.add_rule(nt_i, GrammarRule::make_op(smtlib::STR_LEN, {nt_s}));
    g.add_rule(nt_i, GrammarRule::make_op(smtlib::STR_INDEXOF, {nt_s, nt_s, nt_i}));

    if (include_ite) {
        g.add_rule(nt_b, GrammarRule::make_op(smtlib::STR_CONTAINS, {nt_s, nt_s}));
        g.add_rule(nt_b, GrammarRule::make_op(smtlib::STR_PREFIXOF, {nt_s, nt_s}));
        g.add_rule(nt_b, GrammarRule::make_op(smtlib::STR_SUFFIXOF, {nt_s, nt_s}));
        g.add_rule(nt_b, GrammarRule::make_op(smtlib::EQUALS, {nt_s, nt_s}));
    }
    return g;
}

void test_pbe_strings() {
    helix_test::SilentLogger log;
    OptionMap opts = make_opts(log, true, true, true);

    // 3a. FlashFill Initials: "First Last" -> "F.L."
    // Also includes distracting constants ("#", "XYZ") to exercise negative-substring pruning!
    {
        Theory th(Logics::all_logic());
        SygusSolver solver(th, opts);
        TermVariable* px = th.create_term_variable("x", th.get_string_sort());
        SygusGrammar g = build_flashfill_string_grammar(th, px, {" ", ".", "#", "XYZ"}, false);

        FunctionSymbol* f =
            solver.synth_fun("initials", std::array<TermVariable*, 1>{px}, th.get_string_sort(), &g);
        solver.add_constraint(th.mk_eq(th.term(f, th.string_lit("First Last")), th.string_lit("F.L.")));
        solver.add_constraint(th.mk_eq(th.term(f, th.string_lit("John Doe")), th.string_lit("J.D.")));
        solver.add_constraint(th.mk_eq(th.term(f, th.string_lit("Ada Lovelace")), th.string_lit("A.L.")));

        SynthResult res = solver.check_synth();
        CHECK(res.status == SynthStatus::SOLUTION);
        CHECK(res.solutions.size() == 1);
        CHECK(SygusSolver::term_matches_grammar(th, g, res.solutions[0].body));
        CHECK(solver.last_unif_stats().leaves_pruned_substr > 0);
        CHECK(solver.last_unif_stats().concat_attempts > 0);

        // Verify generalization on an unseen test name!
        SygusEvaluator ev(th);
        SamplePoint unseen = {ConcreteValue::from_ascii("Grace Hopper")};
        ConcreteValue out = ev.eval_point(res.solutions[0].body, unseen, std::array<TermVariable*, 1>{px});
        CHECK(out == ConcreteValue::from_ascii("G.H."));
    }

    // 3b. Extract first token before space: "hello world" -> "hello"
    {
        Theory th(Logics::all_logic());
        SygusSolver solver(th, opts);
        TermVariable* px = th.create_term_variable("x", th.get_string_sort());
        SygusGrammar g = build_flashfill_string_grammar(th, px, {" ", ","}, false);

        FunctionSymbol* f =
            solver.synth_fun("first_word", std::array<TermVariable*, 1>{px}, th.get_string_sort(), &g);
        solver.add_constraint(th.mk_eq(th.term(f, th.string_lit("hello world")), th.string_lit("hello")));
        solver.add_constraint(th.mk_eq(th.term(f, th.string_lit("foo bar baz")), th.string_lit("foo")));
        solver.add_constraint(th.mk_eq(th.term(f, th.string_lit("alpha beta")), th.string_lit("alpha")));

        SynthResult res = solver.check_synth();
        CHECK(res.status == SynthStatus::SOLUTION);
        CHECK(res.solutions.size() == 1);
        CHECK(SygusSolver::term_matches_grammar(th, g, res.solutions[0].body));

        SygusEvaluator ev(th);
        SamplePoint unseen = {ConcreteValue::from_ascii("helix solver")};
        ConcreteValue out = ev.eval_point(res.solutions[0].body, unseen, std::array<TermVariable*, 1>{px});
        CHECK(out == ConcreteValue::from_ascii("helix"));
    }

    // 3c. Prefix + Suffix wrapping: "abc" -> "[abc]"
    {
        Theory th(Logics::all_logic());
        SygusSolver solver(th, opts);
        TermVariable* px = th.create_term_variable("x", th.get_string_sort());
        SygusGrammar g = build_flashfill_string_grammar(th, px, {"[", "]", "unused"}, false);

        FunctionSymbol* f =
            solver.synth_fun("wrap", std::array<TermVariable*, 1>{px}, th.get_string_sort(), &g);
        solver.add_constraint(th.mk_eq(th.term(f, th.string_lit("abc")), th.string_lit("[abc]")));
        solver.add_constraint(th.mk_eq(th.term(f, th.string_lit("hi")), th.string_lit("[hi]")));

        SynthResult res = solver.check_synth();
        CHECK(res.status == SynthStatus::SOLUTION);
        CHECK(res.solutions.size() == 1);
        CHECK(SygusSolver::term_matches_grammar(th, g, res.solutions[0].body));
    }

    // 3d. Conditional formatting (ITE + str.++ + str.substr):
    //     if contains(x, "@") then prefix before "@" else x ++ "@default"
    {
        Theory th(Logics::all_logic());
        SygusSolver solver(th, opts);
        TermVariable* px = th.create_term_variable("x", th.get_string_sort());
        SygusGrammar g = build_flashfill_string_grammar(th, px, {"@", "@default"}, true);

        FunctionSymbol* f =
            solver.synth_fun("fmt_user", std::array<TermVariable*, 1>{px}, th.get_string_sort(), &g);
        solver.add_constraint(th.mk_eq(th.term(f, th.string_lit("alice@mail")), th.string_lit("alice")));
        solver.add_constraint(th.mk_eq(th.term(f, th.string_lit("bob")), th.string_lit("bob@default")));
        solver.add_constraint(th.mk_eq(th.term(f, th.string_lit("carol@org")), th.string_lit("carol")));
        solver.add_constraint(th.mk_eq(th.term(f, th.string_lit("dave")), th.string_lit("dave@default")));

        SynthResult res = solver.check_synth();
        CHECK(res.status == SynthStatus::SOLUTION);
        CHECK(res.solutions.size() == 1);
        CHECK(SygusSolver::term_matches_grammar(th, g, res.solutions[0].body));
        CHECK(solver.last_unif_stats().tree_attempts > 0);
    }
}

// =========================================================================
// 4. PBE-BV (Multi-Example BV8 Bitwise & BV32 ITE Synthesis)
// =========================================================================

void test_pbe_bv() {
    helix_test::SilentLogger log;
    OptionMap opts = make_opts(log, true, true, true);

    // 4a. BV8 bitwise combine: f(x, y) = bvor(bvand(x, #x0f), bvand(y, #xf0))
    {
        Theory th(Logics::all_logic());
        SygusSolver solver(th, opts);
        Sort* bv8 = th.get_bitvec_sort(8);
        TermVariable* px = th.create_term_variable("x", bv8);
        TermVariable* py = th.create_term_variable("y", bv8);

        SygusGrammar g;
        g.formal_params = {px, py};
        NtId nt_v = g.add_nonterminal("V", bv8);
        g.start_nt = nt_v;
        g.add_rule(nt_v, GrammarRule::make_var(px));
        g.add_rule(nt_v, GrammarRule::make_var(py));
        g.add_rule(nt_v, GrammarRule::make_constant(th.bitvec_const(BigInt(0x0f), 8)));
        g.add_rule(nt_v, GrammarRule::make_constant(th.bitvec_const(BigInt(0xf0), 8)));
        g.add_rule(nt_v, GrammarRule::make_op(smtlib::BVAND, {nt_v, nt_v}));
        g.add_rule(nt_v, GrammarRule::make_op(smtlib::BVOR, {nt_v, nt_v}));
        g.add_rule(nt_v, GrammarRule::make_op(smtlib::BVXOR, {nt_v, nt_v}));

        FunctionSymbol* f = solver.synth_fun("nibble_mix", std::array<TermVariable*, 2>{px, py}, bv8, &g);

        auto add_io = [&](uint64_t xv, uint64_t yv) {
            uint64_t out = (xv & 0x0fULL) | (yv & 0xf0ULL);
            solver.add_constraint(th.mk_eq(
                th.term(f, th.bitvec_const(BigInt(xv), 8), th.bitvec_const(BigInt(yv), 8)),
                th.bitvec_const(BigInt(out), 8)));
        };
        add_io(0x12, 0x34);
        add_io(0xab, 0xcd);
        add_io(0x00, 0xff);
        add_io(0xff, 0x00);
        add_io(0x5a, 0xa5);

        SynthResult res = solver.check_synth();
        CHECK(res.status == SynthStatus::SOLUTION);
        CHECK(res.solutions.size() == 1);
        CHECK(SygusSolver::term_matches_grammar(th, g, res.solutions[0].body));
        CHECK(solver.last_unif_stats().bv_attempts > 0);
    }

    // 4b. BV32 multi-example 3-branch ITE synthesis via Shannon-entropy PointSeparator
    {
        Theory th(Logics::all_logic());
        SygusSolver solver(th, opts);
        Sort* bv32 = th.get_bitvec_sort(32);
        TermVariable* px = th.create_term_variable("x", bv32);
        TermVariable* py = th.create_term_variable("y", bv32);

        SygusGrammar g;
        g.formal_params = {px, py};
        NtId nt_v = g.add_nonterminal("V", bv32);
        NtId nt_b = g.add_nonterminal("B", th.bool_sort());
        g.start_nt = nt_v;
        g.add_rule(nt_v, GrammarRule::make_var(px));
        g.add_rule(nt_v, GrammarRule::make_var(py));
        g.add_rule(nt_v, GrammarRule::make_constant(th.bitvec_const(BigInt(0), 32)));
        g.add_rule(nt_v, GrammarRule::make_op(smtlib::BVADD, {nt_v, nt_v}));
        g.add_rule(nt_v, GrammarRule::make_op(smtlib::ITE, {nt_b, nt_v, nt_v}));
        g.add_rule(nt_b, GrammarRule::make_op(smtlib::EQUALS, {nt_v, nt_v}));
        g.add_rule(nt_b, GrammarRule::make_op(smtlib::BVULT, {nt_v, nt_v}));

        FunctionSymbol* f = solver.synth_fun("bv32_sel", std::array<TermVariable*, 2>{px, py}, bv32, &g);

        // Spec on examples: x == y -> 0; x <u y -> y; x >u y -> x + y
        auto add_io = [&](uint32_t xv, uint32_t yv) {
            uint32_t out = (xv == yv) ? 0u : ((xv < yv) ? yv : (xv + yv));
            solver.add_constraint(th.mk_eq(
                th.term(f, th.bitvec_const(BigInt(xv), 32), th.bitvec_const(BigInt(yv), 32)),
                th.bitvec_const(BigInt(out), 32)));
        };
        add_io(5, 5);
        add_io(100, 100);
        add_io(3, 10);
        add_io(1, 50000);
        add_io(20, 4);
        add_io(1000, 7);

        SynthResult res = solver.check_synth();
        CHECK(res.status == SynthStatus::SOLUTION);
        CHECK(res.solutions.size() == 1);
        CHECK(SygusSolver::term_matches_grammar(th, g, res.solutions[0].body));
        CHECK(solver.last_unif_stats().tree_attempts > 0);
    }
}

// =========================================================================
// 5. CLIA Piecewise Functions via CegisUnif (max4, max5, array_search_3, clamp)
// =========================================================================

void test_cegis_unif_clia() {
    helix_test::SilentLogger log;
    OptionMap opts = make_opts(log, true, true, true);
    opts.set(smtlib::SYGUS_SI, false); // Exercise CegisUnif decision-tree synthesis directly.

    // 5a. max4(x, y, z, w) with --check-synth-sol
    {
        Theory th(Logics::all_logic());
        SygusSolver solver(th, opts);
        Sort* s_int = th.int_sort();
        TermVariable* p1 = th.create_term_variable("x1", s_int);
        TermVariable* p2 = th.create_term_variable("x2", s_int);
        TermVariable* p3 = th.create_term_variable("x3", s_int);
        TermVariable* p4 = th.create_term_variable("x4", s_int);
        FunctionSymbol* f = solver.synth_fun(
            "max4", std::array<TermVariable*, 4>{p1, p2, p3, p4}, s_int);

        TermVariable* v1 = solver.declare_sygus_var("v1", s_int);
        TermVariable* v2 = solver.declare_sygus_var("v2", s_int);
        TermVariable* v3 = solver.declare_sygus_var("v3", s_int);
        TermVariable* v4 = solver.declare_sygus_var("v4", s_int);
        Term* app = th.term(f, std::array<Term*, 4>{v1, v2, v3, v4});

        solver.add_constraint(th.term(smtlib::GEQ, std::array<Term*, 2>{app, v1}));
        solver.add_constraint(th.term(smtlib::GEQ, std::array<Term*, 2>{app, v2}));
        solver.add_constraint(th.term(smtlib::GEQ, std::array<Term*, 2>{app, v3}));
        solver.add_constraint(th.term(smtlib::GEQ, std::array<Term*, 2>{app, v4}));
        solver.add_constraint(th.mk_or(std::array<Term*, 4>{
            th.mk_eq(app, v1), th.mk_eq(app, v2), th.mk_eq(app, v3), th.mk_eq(app, v4)}));

        SynthResult res = solver.check_synth();
        CHECK(res.status == SynthStatus::SOLUTION);
        CHECK(res.solutions.size() == 1);
        CHECK(solver.last_unif_stats().tree_attempts > 0);
    }

    // 5b. max5(x1, x2, x3, x4, x5) with --check-synth-sol
    {
        Theory th(Logics::all_logic());
        SygusSolver solver(th, opts);
        Sort* s_int = th.int_sort();
        TermVariable* p1 = th.create_term_variable("x1", s_int);
        TermVariable* p2 = th.create_term_variable("x2", s_int);
        TermVariable* p3 = th.create_term_variable("x3", s_int);
        TermVariable* p4 = th.create_term_variable("x4", s_int);
        TermVariable* p5 = th.create_term_variable("x5", s_int);
        FunctionSymbol* f = solver.synth_fun(
            "max5", std::array<TermVariable*, 5>{p1, p2, p3, p4, p5}, s_int);

        TermVariable* v1 = solver.declare_sygus_var("v1", s_int);
        TermVariable* v2 = solver.declare_sygus_var("v2", s_int);
        TermVariable* v3 = solver.declare_sygus_var("v3", s_int);
        TermVariable* v4 = solver.declare_sygus_var("v4", s_int);
        TermVariable* v5 = solver.declare_sygus_var("v5", s_int);
        Term* app = th.term(f, std::array<Term*, 5>{v1, v2, v3, v4, v5});

        solver.add_constraint(th.term(smtlib::GEQ, std::array<Term*, 2>{app, v1}));
        solver.add_constraint(th.term(smtlib::GEQ, std::array<Term*, 2>{app, v2}));
        solver.add_constraint(th.term(smtlib::GEQ, std::array<Term*, 2>{app, v3}));
        solver.add_constraint(th.term(smtlib::GEQ, std::array<Term*, 2>{app, v4}));
        solver.add_constraint(th.term(smtlib::GEQ, std::array<Term*, 2>{app, v5}));
        solver.add_constraint(th.mk_or(std::array<Term*, 5>{
            th.mk_eq(app, v1), th.mk_eq(app, v2), th.mk_eq(app, v3),
            th.mk_eq(app, v4), th.mk_eq(app, v5)}));

        SynthResult res = solver.check_synth();
        CHECK(res.status == SynthStatus::SOLUTION);
        CHECK(res.solutions.size() == 1);
        CHECK(solver.last_unif_stats().tree_attempts > 0);
    }

    // 5c. array_search_3(x1, x2, x3, k) with --check-synth-sol
    {
        Theory th(Logics::all_logic());
        SygusSolver solver(th, opts);
        Sort* s_int = th.int_sort();
        TermVariable* x1 = th.create_term_variable("x1", s_int);
        TermVariable* x2 = th.create_term_variable("x2", s_int);
        TermVariable* x3 = th.create_term_variable("x3", s_int);
        TermVariable* k = th.create_term_variable("k", s_int);
        FunctionSymbol* find_idx = solver.synth_fun(
            "findIdx", std::array<TermVariable*, 4>{x1, x2, x3, k}, s_int);

        TermVariable* v1 = solver.declare_sygus_var("v1", s_int);
        TermVariable* v2 = solver.declare_sygus_var("v2", s_int);
        TermVariable* v3 = solver.declare_sygus_var("v3", s_int);
        TermVariable* vk = solver.declare_sygus_var("vk", s_int);
        Term* app = th.term(find_idx, std::array<Term*, 4>{v1, v2, v3, vk});

        Term* sorted = th.mk_and(std::array<Term*, 2>{
            th.term(smtlib::LT, std::array<Term*, 2>{v1, v2}),
            th.term(smtlib::LT, std::array<Term*, 2>{v2, v3})});

        solver.add_constraint(th.mk_implies(
            sorted,
            th.mk_implies(th.term(smtlib::LT, std::array<Term*, 2>{vk, v1}),
                          th.mk_eq(app, th.numeral(0, s_int)))));
        solver.add_constraint(th.mk_implies(
            sorted,
            th.mk_implies(th.term(smtlib::GT, std::array<Term*, 2>{vk, v3}),
                          th.mk_eq(app, th.numeral(3, s_int)))));
        solver.add_constraint(th.mk_implies(
            sorted,
            th.mk_implies(
                th.mk_and(std::array<Term*, 2>{
                    th.term(smtlib::GT, std::array<Term*, 2>{vk, v1}),
                    th.term(smtlib::LT, std::array<Term*, 2>{vk, v2})}),
                th.mk_eq(app, th.numeral(1, s_int)))));
        solver.add_constraint(th.mk_implies(
            sorted,
            th.mk_implies(
                th.mk_and(std::array<Term*, 2>{
                    th.term(smtlib::GT, std::array<Term*, 2>{vk, v2}),
                    th.term(smtlib::LT, std::array<Term*, 2>{vk, v3})}),
                th.mk_eq(app, th.numeral(2, s_int)))));

        SynthResult res = solver.check_synth();
        CHECK(res.status == SynthStatus::SOLUTION);
        CHECK(res.solutions.size() == 1);
        CHECK(solver.last_unif_stats().tree_attempts > 0);
    }

    // 5d. Piecewise linear clamping: clamp(x, lo, hi)
    {
        Theory th(Logics::all_logic());
        SygusSolver solver(th, opts);
        Sort* s_int = th.int_sort();
        TermVariable* px = th.create_term_variable("x", s_int);
        TermVariable* plo = th.create_term_variable("lo", s_int);
        TermVariable* phi = th.create_term_variable("hi", s_int);
        FunctionSymbol* clamp = solver.synth_fun(
            "clamp", std::array<TermVariable*, 3>{px, plo, phi}, s_int);

        TermVariable* vx = solver.declare_sygus_var("vx", s_int);
        TermVariable* vlo = solver.declare_sygus_var("vlo", s_int);
        TermVariable* vhi = solver.declare_sygus_var("vhi", s_int);
        Term* app = th.term(clamp, std::array<Term*, 3>{vx, vlo, vhi});

        solver.add_assume(th.term(smtlib::LEQ, std::array<Term*, 2>{vlo, vhi}));
        solver.add_constraint(th.mk_implies(
            th.term(smtlib::LT, std::array<Term*, 2>{vx, vlo}),
            th.mk_eq(app, vlo)));
        solver.add_constraint(th.mk_implies(
            th.term(smtlib::GT, std::array<Term*, 2>{vx, vhi}),
            th.mk_eq(app, vhi)));
        solver.add_constraint(th.mk_implies(
            th.mk_and(std::array<Term*, 2>{
                th.term(smtlib::LEQ, std::array<Term*, 2>{vlo, vx}),
                th.term(smtlib::LEQ, std::array<Term*, 2>{vx, vhi})}),
            th.mk_eq(app, vx)));

        SynthResult res = solver.check_synth();
        CHECK(res.status == SynthStatus::SOLUTION);
        CHECK(res.solutions.size() == 1);
        CHECK(solver.last_unif_stats().tree_attempts > 0);
    }

    // 5e. Multi-call refinement lemma via CegisUnif purification:
    //     f(x) = f(-x) /\ f(x) >= x /\ f(x) >= -x /\ (f(x) = x \/ f(x) = -x)
    {
        Theory th(Logics::all_logic());
        SygusSolver solver(th, opts);
        Sort* s_int = th.int_sort();
        TermVariable* px = th.create_term_variable("x", s_int);

        SygusGrammar g;
        g.formal_params = {px};
        NtId nt_i = g.add_nonterminal("I", s_int);
        NtId nt_b = g.add_nonterminal("B", th.bool_sort());
        g.start_nt = nt_i;
        g.add_rule(nt_i, GrammarRule::make_var(px));
        g.add_rule(nt_i, GrammarRule::make_constant(th.numeral(0, s_int)));
        g.add_rule(nt_i, GrammarRule::make_op(smtlib::MINUS, {nt_i}));
        g.add_rule(nt_i, GrammarRule::make_op(smtlib::ITE, {nt_b, nt_i, nt_i}));
        g.add_rule(nt_b, GrammarRule::make_op(smtlib::LEQ, {nt_i, nt_i}));

        FunctionSymbol* abs_fn = solver.synth_fun("abs_sym", std::array<TermVariable*, 1>{px}, s_int, &g);

        TermVariable* vx = solver.declare_sygus_var("vx", s_int);
        Term* neg_vx = th.term(smtlib::MINUS, std::array<Term*, 1>{vx});
        Term* fx = th.term(abs_fn, vx);
        Term* fnx = th.term(abs_fn, neg_vx);

        solver.add_constraint(th.mk_eq(fx, fnx));
        solver.add_constraint(th.term(smtlib::GEQ, std::array<Term*, 2>{fx, vx}));
        solver.add_constraint(th.term(smtlib::GEQ, std::array<Term*, 2>{fx, neg_vx}));
        solver.add_constraint(th.mk_or(std::array<Term*, 2>{
            th.mk_eq(fx, vx), th.mk_eq(fx, neg_vx)}));

        SynthResult res = solver.check_synth();
        CHECK(res.status == SynthStatus::SOLUTION);
        CHECK(res.solutions.size() == 1);
        CHECK(SygusSolver::term_matches_grammar(th, g, res.solutions[0].body));
        CHECK(solver.last_unif_stats().tree_attempts > 0);
    }
}

// =========================================================================
// 6. Option Gating (:sygus-pbe false / :sygus-unif false)
// =========================================================================

void test_option_gating() {
    helix_test::SilentLogger log;
    OptionMap opts = make_opts(log, true, /*enable_pbe=*/false, /*enable_unif=*/false);

    Theory th(Logics::all_logic());
    SygusSolver solver(th, opts);
    Sort* s_int = th.int_sort();
    TermVariable* px = th.create_term_variable("x", s_int);
    FunctionSymbol* f = solver.synth_fun("inc", std::array<TermVariable*, 1>{px}, s_int);

    solver.add_constraint(th.mk_eq(th.term(f, th.numeral(0, s_int)), th.numeral(1, s_int)));
    solver.add_constraint(th.mk_eq(th.term(f, th.numeral(5, s_int)), th.numeral(6, s_int)));

    SynthResult res = solver.check_synth();
    CHECK(res.status == SynthStatus::SOLUTION);
    // Neither PBE nor Unif ran -> fell back cleanly to CegisEngine.
    CHECK(solver.last_unif_stats().leaves_enumerated == 0);
}

// =========================================================================
// 7. Unit-Alias Start NT, Template-ITE BV64 Combinator, BVADD, & Large String PBE
// =========================================================================

void test_pbe_advanced_slia_and_bv() {
    helix_test::SilentLogger log;
    OptionMap opts = make_opts(log, true, true, true);

    // 7a. Unit-alias start nonterminal (`Start -> ntString`) with str.++, ite, inner Int ite,
    //     and many irrelevant string constants (exercising unit-alias unwrapping, cross-NT
    //     recursive ITE stripping, ground condition filtering, and irrelevant-constant pruning).
    {
        Theory th(Logics::all_logic());
        SygusSolver solver(th, opts);
        Sort* s_str = th.get_string_sort();
        Sort* s_int = th.int_sort();
        Sort* s_bool = th.bool_sort();
        TermVariable* px = th.create_term_variable("x", s_str);

        SygusGrammar g;
        g.formal_params = {px};
        NtId nt_start = g.add_nonterminal("Start", s_str);
        NtId nt_s = g.add_nonterminal("ntString", s_str);
        NtId nt_i = g.add_nonterminal("ntInt", s_int);
        NtId nt_b = g.add_nonterminal("ntBool", s_bool);
        g.start_nt = nt_start;

        // Unit-alias wrapper: Start -> ntString
        g.add_rule(nt_start, GrammarRule::make_chain(th, s_str, nt_s));

        g.add_rule(nt_s, GrammarRule::make_var(px));
        for (const char* lit : {"", " ", ",", "USA", "NY", "New York",
                                "AK", "AZ", "AR", "CO", "DE", "FL", "GA", "HI",
                                "ID", "IN", "IA", "KS", "KY", "LA", "ME", "MN"}) {
            g.add_rule(nt_s, GrammarRule::make_constant(th.string_lit(lit)));
        }
        g.add_rule(nt_s, GrammarRule::make_op(smtlib::STR_CONCAT, {nt_s, nt_s}));
        g.add_rule(nt_s, GrammarRule::make_op(smtlib::STR_REPLACE, {nt_s, nt_s, nt_s}));
        g.add_rule(nt_s, GrammarRule::make_op(smtlib::STR_SUBSTR, {nt_s, nt_i, nt_i}));
        g.add_rule(nt_s, GrammarRule::make_op(smtlib::ITE, {nt_b, nt_s, nt_s}));

        g.add_rule(nt_i, GrammarRule::make_constant(th.numeral(0, s_int)));
        g.add_rule(nt_i, GrammarRule::make_constant(th.numeral(1, s_int)));
        g.add_rule(nt_i, GrammarRule::make_op(smtlib::PLUS, {nt_i, nt_i}));
        g.add_rule(nt_i, GrammarRule::make_op(smtlib::STR_LEN, {nt_s}));
        g.add_rule(nt_i, GrammarRule::make_op(smtlib::STR_INDEXOF, {nt_s, nt_s, nt_i}));
        g.add_rule(nt_i, GrammarRule::make_op(smtlib::ITE, {nt_b, nt_i, nt_i}));

        g.add_rule(nt_b, GrammarRule::make_constant(th.true_term()));
        g.add_rule(nt_b, GrammarRule::make_constant(th.false_term()));
        g.add_rule(nt_b, GrammarRule::make_op(smtlib::STR_CONTAINS, {nt_s, nt_s}));
        g.add_rule(nt_b, GrammarRule::make_op(smtlib::STR_SUFFIXOF, {nt_s, nt_s}));

        SygusUnifStrategy strat = SygusUnifStrategy::analyze(g);
        CHECK(strat.start_nt == nt_s);
        CHECK(strat.has_ite);
        CHECK(strat.has_concat_prefix);
        CHECK(strat.has_concat_suffix);

        FunctionSymbol* f = solver.synth_fun("norm_loc", std::array<TermVariable*, 1>{px}, s_str, &g);
        solver.add_constraint(th.mk_eq(th.term(f, th.string_lit("Boston, MA")),
                                       th.string_lit("Boston, MA, USA")));
        solver.add_constraint(th.mk_eq(th.term(f, th.string_lit("Austin, TX, USA")),
                                       th.string_lit("Austin, TX, USA")));
        solver.add_constraint(th.mk_eq(th.term(f, th.string_lit("Ithaca, New York, USA")),
                                       th.string_lit("Ithaca, NY, USA")));
        solver.add_constraint(th.mk_eq(th.term(f, th.string_lit("Chicago, IL")),
                                       th.string_lit("Chicago, IL, USA")));

        SynthResult res = solver.check_synth();
        CHECK(res.status == SynthStatus::SOLUTION);
        CHECK(res.solutions.size() == 1);
        CHECK(SygusSolver::term_matches_grammar(th, g, res.solutions[0].body));
        CHECK(solver.last_unif_stats().tree_attempts > 0);
    }

    // 7b. Template-based BV64 ITE combinator (`im(c, t, e) := (ite (= c #x1) t e)`) with
    //     `cond_nt == leaf_nt`, verifying shared condition harvesting + decision-tree synthesis.
    {
        Theory th(Logics::all_logic());
        SygusSolver solver(th, opts);
        Sort* bv64 = th.get_bitvec_sort(64);
        TermVariable* px = th.create_term_variable("x", bv64);

        Term* bv0 = th.bitvec_const(BigInt(0), 64);
        Term* bv1 = th.bitvec_const(BigInt(1), 64);
        Term* bv2 = th.bitvec_const(BigInt(2), 64);

        TermVariable* s0 = th.create_term_variable("__im_c", bv64);
        TermVariable* s1 = th.create_term_variable("__im_t", bv64);
        TermVariable* s2 = th.create_term_variable("__im_e", bv64);
        Term* im_tpl = th.mk_ite(th.mk_eq(s0, bv1), s1, s2);

        SygusGrammar g;
        g.formal_params = {px};
        NtId nt_s = g.add_nonterminal("Start", bv64);
        g.start_nt = nt_s;
        g.add_rule(nt_s, GrammarRule::make_var(px));
        g.add_rule(nt_s, GrammarRule::make_constant(bv0));
        g.add_rule(nt_s, GrammarRule::make_constant(bv1));
        g.add_rule(nt_s, GrammarRule::make_constant(bv2));
        g.add_rule(nt_s, GrammarRule::make_op(smtlib::BVAND, {nt_s, nt_s}));
        g.add_rule(nt_s, GrammarRule::make_op(smtlib::BVADD, {nt_s, nt_s}));
        g.add_rule(nt_s, GrammarRule::make_op(smtlib::BVLSHR, {nt_s, nt_s}));
        g.add_rule(nt_s, GrammarRule::make_template(im_tpl, {s0, s1, s2}, {nt_s, nt_s, nt_s}));

        SygusUnifStrategy strat = SygusUnifStrategy::analyze(g);
        CHECK(strat.has_ite);
        CHECK(strat.ite_node.is_template_ite);
        CHECK(strat.ite_node.has_cond_eq_const);
        CHECK(strat.ite_node.cond_nt == nt_s);
        CHECK(strat.has_bv_add);

        FunctionSymbol* f = solver.synth_fun("bv64_im", std::array<TermVariable*, 1>{px}, bv64, &g);
        // If lowest bit of x is 1 -> x + 2, else -> x >> 1.
        for (uint64_t xv : {0ULL, 1ULL, 2ULL, 3ULL, 10ULL, 11ULL, 42ULL, 43ULL}) {
            uint64_t out = ((xv & 1ULL) == 1ULL) ? (xv + 2ULL) : (xv >> 1ULL);
            solver.add_constraint(th.mk_eq(
                th.term(f, th.bitvec_const(BigInt(xv), 64)),
                th.bitvec_const(BigInt(out), 64)));
        }

        SynthResult res = solver.check_synth();
        CHECK(res.status == SynthStatus::SOLUTION);
        CHECK(res.solutions.size() == 1);
        CHECK(SygusSolver::term_matches_grammar(th, g, res.solutions[0].body));
        CHECK(solver.last_unif_stats().tree_attempts > 0);
    }

    // 7c. 2-term BVADD synthesis inside SygusUnifIo BV bitwise/additive solver.
    {
        Theory th(Logics::all_logic());
        SygusSolver solver(th, opts);
        Sort* bv16 = th.get_bitvec_sort(16);
        TermVariable* px = th.create_term_variable("x", bv16);
        TermVariable* py = th.create_term_variable("y", bv16);

        SygusGrammar g;
        g.formal_params = {px, py};
        NtId nt_v = g.add_nonterminal("V", bv16);
        g.start_nt = nt_v;
        g.add_rule(nt_v, GrammarRule::make_var(px));
        g.add_rule(nt_v, GrammarRule::make_var(py));
        g.add_rule(nt_v, GrammarRule::make_constant(th.bitvec_const(BigInt(3), 16)));
        g.add_rule(nt_v, GrammarRule::make_op(smtlib::BVAND, {nt_v, nt_v}));
        g.add_rule(nt_v, GrammarRule::make_op(smtlib::BVADD, {nt_v, nt_v}));

        FunctionSymbol* f = solver.synth_fun("bv16_add_pair", std::array<TermVariable*, 2>{px, py}, bv16, &g);
        // f(x, y) = (x & 3) + (y + 3)
        for (auto [xv, yv] : std::array<std::pair<uint64_t, uint64_t>, 5>{
                 {{5, 10}, {7, 20}, {12, 1}, {0, 100}, {9, 9}}}) {
            uint64_t out = ((xv & 3ULL) + (yv + 3ULL)) & 0xffffULL;
            solver.add_constraint(th.mk_eq(
                th.term(f, th.bitvec_const(BigInt(xv), 16), th.bitvec_const(BigInt(yv), 16)),
                th.bitvec_const(BigInt(out), 16)));
        }

        SynthResult res = solver.check_synth();
        CHECK(res.status == SynthStatus::SOLUTION);
        CHECK(res.solutions.size() == 1);
        CHECK(SygusSolver::term_matches_grammar(th, g, res.solutions[0].body));
    }

    // 7d. >16-example String PBE exercising incremental active-example subsampling.
    {
        Theory th(Logics::all_logic());
        SygusSolver solver(th, opts);
        TermVariable* px = th.create_term_variable("name", th.get_string_sort());
        SygusGrammar g = build_flashfill_string_grammar(th, px, {" ", "+", "-", "(", ")"}, false);

        FunctionSymbol* f = solver.synth_fun("fmt_phone", std::array<TermVariable*, 1>{px},
                                             th.get_string_sort(), &g);
        for (int i = 1; i <= 24; ++i) {
            std::string cc = "+" + std::to_string(i * 7);
            std::string area = std::to_string(100 + i * 3);
            std::string rest = std::to_string(200 + i) + "-" + std::to_string(300 + i);
            solver.add_constraint(th.mk_eq(
                th.term(f, th.string_lit(cc + " " + area + "-" + rest)),
                th.string_lit(cc + " (" + area + ") " + rest)));
        }

        SynthResult res = solver.check_synth();
        CHECK(res.status == SynthStatus::SOLUTION);
        CHECK(res.solutions.size() == 1);
        CHECK(SygusSolver::term_matches_grammar(th, g, res.solutions[0].body));
    }
}

} // namespace

int run_sygus_pbe_unif_tests() {
    test_unif_data_structures();
    test_pbe_contradictions_and_multifun();
    test_pbe_strings();
    test_pbe_bv();
    test_cegis_unif_clia();
    test_option_gating();
    test_pbe_advanced_slia_and_bv();
    std::cout << "test_sygus_pbe_unif: ALL PASSED\n";
    return 0;
}
