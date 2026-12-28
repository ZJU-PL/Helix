#include "logic/bigint.hpp"
#include "logic/logics.hpp"
#include "logic/rational.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/theory.hpp"
#include "sygus/sygus_enumerator.hpp"
#include "sygus/sygus_grammar.hpp"
#include "sygus/sygus_grammar_cons.hpp"
#include "sygus/sygus_grammar_norm.hpp"

#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <string>
#include <unordered_map>
#include <unordered_set>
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
using namespace helix::sygus;

namespace {

int g_passed = 0;

// Counts exact occurrences of every TermVariable in a Term AST (tree count, not DAG count).
void count_var_occurrences(const Term* t, std::unordered_map<const TermVariable*, size_t>& counts) {
    if (!t) return;
    if (t->is_variable()) {
        ++counts[t->as_var()];
        return;
    }
    if (t->is_application()) {
        for (Term* p : t->as_app()->parameters()) {
            count_var_occurrences(p, counts);
        }
    }
}

bool term_contains_subterm_str(const Term* t, std::string_view needle) {
    return t && t->to_string().find(needle) != std::string::npos;
}

Term* mk_app(Theory& th, std::string_view name, std::initializer_list<Term*> args) {
    std::vector<Term*> v(args);
    return th.term(name, v);
}

Term* mk_inst(Theory& th, const GrammarRule& rule, std::initializer_list<Term*> children) {
    std::vector<Term*> v(children);
    return SygusGrammar::instantiate_rule(th, rule, v);
}

// -----------------------------------------------------------------------------
// Test 1: SygusGrammar IR, well-foundedness, pruning, generalization, helpers
// -----------------------------------------------------------------------------
void test_grammar_ir_and_helpers() {
    Theory th(Logics::all_logic());
    Sort* int_s = th.int_sort();
    Sort* bool_s = th.bool_sort();
    Sort* bv8 = th.get_bitvec_sort(8);

    // Formal param named "Start" must NEVER collide with nonterminal named "Start".
    TermVariable* x_param = th.create_term_variable("Start", int_s);
    TermVariable* y_param = th.create_term_variable("y", int_s);
    const uint32_t terms_before = th.num_terms();

    SygusGrammar g;
    g.formal_params = {x_param, y_param};
    NtId nt_start = g.add_nonterminal("Start", int_s);
    NtId nt_bool = g.add_nonterminal("B", bool_s);
    NtId nt_dead = g.add_nonterminal("Dead", int_s);
    NtId nt_unreach = g.add_nonterminal("Unreach", int_s);
    NtId nt_bv = g.add_nonterminal("BV8", bv8);

    // Adding nonterminals must NOT allocate any TermVariable in Theory.
    CHECK(th.num_terms() == terms_before);
    CHECK(nt_start == 0);
    CHECK(g.find_nonterminal("B") == nt_bool);
    CHECK(g.find_nonterminal("missing") == kInvalidNt);

    g.add_rule(nt_start, GrammarRule::make_constant(th.numeral(0, int_s)));
    g.add_rule(nt_start, GrammarRule::make_var(x_param));
    g.add_rule(nt_start, GrammarRule::make_op(smtlib::PLUS, {nt_start, nt_start}));
    g.add_rule(nt_start, GrammarRule::make_op(th.get_ite_fun(int_s), {nt_bool, nt_start, nt_start}));
    g.add_rule(nt_start, GrammarRule::make_op(smtlib::PLUS, {nt_start, nt_dead}));

    g.add_rule(nt_bool, GrammarRule::make_constant(th.true_term()));
    g.add_rule(nt_bool, GrammarRule::make_op(th.and_fun(), {nt_bool, nt_bool}));
    g.add_rule(nt_bool, GrammarRule::make_op(smtlib::LEQ, {nt_start, nt_start}));

    // Unproductive cycle: Dead -> (+ Dead Dead)
    g.add_rule(nt_dead, GrammarRule::make_op(smtlib::PLUS, {nt_dead, nt_dead}));
    // Productive but unreachable: Unreach -> 42
    g.add_rule(nt_unreach, GrammarRule::make_constant(th.numeral(42, int_s)));
    // Indexed OP_APP test on unreachable BV8
    g.add_rule(nt_bv, GrammarRule::make_constant(th.bitvec_const(BigInt(5), 8)));
    g.add_rule(nt_bv, GrammarRule::make_op(smtlib::ROTATE_LEFT, {nt_bv}, {"1"}));

    CHECK(g.is_well_founded());
    CHECK(g.is_nt_well_founded(nt_start));
    CHECK(g.is_nt_well_founded(nt_bool));
    CHECK(!g.is_nt_well_founded(nt_dead));
    CHECK(g.is_nt_well_founded(nt_unreach));
    CHECK(!g.is_finite());
    CHECK(g.has_ite());
    CHECK(g.has_bool_connectives());

    // Prune unproductive & unreachable NTs.
    CHECK(g.prune_unproductive());
    CHECK(g.num_nonterminals() == 2); // Start and B remain
    CHECK(g.start_nt == 0);
    CHECK(g.nt(0).name == "Start");
    CHECK(g.nt(1).name == "B");
    CHECK(g.nt(0).rules.size() == 4); // (+ Start Dead) removed
    CHECK(!g.prune_unproductive());   // Idempotent

    std::string printed = g.to_string();
    CHECK(printed.find("Start") != std::string::npos);
    CHECK(printed.find("ite") != std::string::npos);

    // Completely unproductive grammar.
    SygusGrammar bad;
    NtId s0 = bad.add_nonterminal("S", int_s);
    bad.add_rule(s0, GrammarRule::make_op(smtlib::PLUS, {s0, s0}));
    CHECK(!bad.is_well_founded());
    CHECK(bad.is_finite());
    CHECK(bad.prune_unproductive());
    CHECK(bad.num_nonterminals() == 1);
    CHECK(bad.nt(0).rules.empty());

    // Test generalize_from_symbols (abduction workflow: declared 0-ary SMT symbols -> formal params).
    FunctionSymbol* sym_a = th.declare_fun("a", {}, int_s);
    FunctionSymbol* sym_b = th.declare_fun("b", {}, int_s);
    Term* term_a = th.term(sym_a);
    TermVariable* slot = th.create_fresh_term_variable("__slot", int_s);

    SygusGrammar ag;
    NtId ab_b = ag.add_nonterminal("Start", bool_s);
    NtId ab_i = ag.add_nonterminal("I", int_s);
    ag.add_rule(ab_b, GrammarRule::make_op(smtlib::LEQ, {ab_i, ab_i}));
    ag.add_rule(ab_i, GrammarRule::make_constant(term_a));              // CONSTANT(a)
    ag.add_rule(ab_i, GrammarRule::make_op(sym_b, {}));                 // 0-ary OP_APP(b)
    ag.add_rule(ab_i, GrammarRule::make_template(
                          mk_app(th, smtlib::PLUS, {term_a, slot}), {slot}, {ab_i}));

    std::vector<FunctionSymbol*> free_syms = {sym_a, sym_b};
    auto gen_params = ag.generalize_from_symbols(th, free_syms);
    CHECK(gen_params.size() == 2);
    CHECK(ag.formal_params.size() == 2);
    CHECK(ag.nt(ab_i).rules[0].kind == GrammarRule::Kind::VAR);
    CHECK(ag.nt(ab_i).rules[0].payload == gen_params[0]);
    CHECK(ag.nt(ab_i).rules[1].kind == GrammarRule::Kind::VAR);
    CHECK(ag.nt(ab_i).rules[1].payload == gen_params[1]);
    CHECK(ag.nt(ab_i).rules[2].kind == GrammarRule::Kind::TEMPLATE_TERM);
    // Template payload now references gen_params[0] instead of declared constant `a`.
    Term* inst = mk_inst(th, ag.nt(ab_i).rules[2], {th.numeral(7, int_s)});
    CHECK(inst == mk_app(th, smtlib::PLUS, {gen_params[0], th.numeral(7, int_s)}));

    // Verify indexed OP_APP instantiation (extract).
    GrammarRule ext_rule = GrammarRule::make_op(smtlib::EXTRACT, {0}, {"3", "0"});
    Term* bv_c = th.bitvec_const(BigInt(0xab), 8);
    Term* ext_t = mk_inst(th, ext_rule, {bv_c});
    CHECK(ext_t && ext_t->sort()->is_bitvec_sort() && ext_t->sort()->bitvec_width() == 4);

    std::cout << "[PASS] test_grammar_ir_and_helpers\n";
    ++g_passed;
}

// -----------------------------------------------------------------------------
// Test 2: SygusGrammarCons across all sorts and modes
// -----------------------------------------------------------------------------
void test_grammar_cons_all_sorts() {
    // 2a. Bool & Int (LIA vs NIA, use_disj = false vs true, extra_terms, modes)
    {
        Theory th_lia(Logics::value_of("QF_LIA"));
        Sort* int_s = th_lia.int_sort();
        TermVariable* x = th_lia.create_term_variable("x", int_s);
        TermVariable* vars[1] = {x};

        GrammarConsOptions opts;
        opts.extra_terms = {th_lia.numeral(42, int_s)};
        auto g_simple = SygusGrammarCons::mk_default_grammar(th_lia, int_s, vars, opts);
        CHECK(g_simple.is_well_founded());
        CHECK(g_simple.start_sort()->is_int_sort());
        CHECK(g_simple.has_ite());
        CHECK(g_simple.has_op(smtlib::PLUS));
        CHECK(!g_simple.has_op(smtlib::MUL)); // LIA omits *
        CHECK(g_simple.to_string().find("42") != std::string::npos);

        // No ANY_CONSTANT in SIMPLE mode.
        bool has_any_const_simple = false;
        for (const auto& r : g_simple.nt(g_simple.start_nt).rules) {
            if (r.kind == GrammarRule::Kind::ANY_CONSTANT) has_any_const_simple = true;
        }
        CHECK(!has_any_const_simple);

        // use_disj = false omits `or` and `ite`.
        GrammarConsOptions opts_nodisj;
        opts_nodisj.use_disj = false;
        auto g_nodisj = SygusGrammarCons::mk_default_grammar(th_lia, th_lia.bool_sort(), vars, opts_nodisj);
        CHECK(g_nodisj.is_well_founded());
        CHECK(!g_nodisj.has_ite());
        CHECK(!g_nodisj.has_op(smtlib::OR));
        CHECK(g_nodisj.has_op(smtlib::AND));

        // ANY_CONST mode includes ANY_CONSTANT.
        GrammarConsOptions opts_ac;
        opts_ac.mode = GrammarConsMode::ANY_CONST;
        auto g_ac = SygusGrammarCons::mk_default_grammar(th_lia, int_s, vars, opts_ac);
        bool has_ac = false;
        for (const auto& r : g_ac.nt(g_ac.start_nt).rules) {
            if (r.kind == GrammarRule::Kind::ANY_CONSTANT) has_ac = true;
        }
        CHECK(has_ac);

        // ANY_TERM vs ANY_TERM_CONCISE.
        GrammarConsOptions opts_at;
        opts_at.mode = GrammarConsMode::ANY_TERM;
        auto g_at = SygusGrammarCons::mk_default_grammar(th_lia, int_s, vars, opts_at);
        GrammarConsOptions opts_atc;
        opts_atc.mode = GrammarConsMode::ANY_TERM_CONCISE;
        auto g_atc = SygusGrammarCons::mk_default_grammar(th_lia, int_s, vars, opts_atc);
        CHECK(g_at.is_well_founded() && g_atc.is_well_founded());
        CHECK(g_atc.nt(g_atc.start_nt).rules.size() < g_at.nt(g_at.start_nt).rules.size());
    }

    // 2b. Nonlinear Int, Real, BV (with special consts), FP+RM, String, Array, FF, UF, Datatypes
    {
        Theory th(Logics::all_logic());
        Sort* int_s = th.int_sort();
        Sort* real_s = th.real_sort();
        Sort* bool_s = th.bool_sort();
        Sort* bv8 = th.get_bitvec_sort(8);
        Sort* fp16 = th.get_fp_sort(5, 11);
        Sort* str_s = th.get_string_sort();
        Sort* arr_s = th.get_array_sort(int_s, int_s);
        Sort* ff7 = th.get_finite_field_sort(BigInt(7));

        // Int in ALL (nonlinear) includes *.
        TermVariable* xi = th.create_term_variable("xi", int_s);
        auto g_nia = SygusGrammarCons::mk_default_grammar(th, int_s, {&xi, 1});
        CHECK(g_nia.is_well_founded());
        CHECK(g_nia.has_op(smtlib::MUL));

        // Real
        TermVariable* xr = th.create_term_variable("xr", real_s);
        auto g_real = SygusGrammarCons::mk_default_grammar(th, real_s, {&xr, 1});
        CHECK(g_real.is_well_founded());
        CHECK(g_real.has_op(smtlib::PLUS));

        // BitVec with special constants
        TermVariable* xbv = th.create_term_variable("xbv", bv8);
        GrammarConsOptions bv_opts;
        bv_opts.add_bv_special_consts = true;
        auto g_bv = SygusGrammarCons::mk_default_grammar(th, bv8, {&xbv, 1}, bv_opts);
        CHECK(g_bv.is_well_founded());
        CHECK(g_bv.has_op(smtlib::BVADD));
        CHECK(g_bv.has_op(smtlib::BVAND));
        std::string bv_str = g_bv.to_string();
        CHECK(bv_str.find("bv255 8") != std::string::npos);
        CHECK(bv_str.find("bv128 8") != std::string::npos);
        CHECK(bv_str.find("bv127 8") != std::string::npos);

        // FloatingPoint recursively pulls in RoundingMode
        TermVariable* xfp = th.create_term_variable("xfp", fp16);
        auto g_fp = SygusGrammarCons::mk_default_grammar(th, fp16, {&xfp, 1});
        CHECK(g_fp.is_well_founded());
        CHECK(g_fp.has_op(smtlib::FP_ADD));
        bool found_rm_nt = false;
        for (const auto& nt : g_fp.nonterminals) {
            if (nt.sort->is_rm_sort()) found_rm_nt = true;
        }
        CHECK(found_rm_nt);

        // String recursively pulls in Int
        TermVariable* xs = th.create_term_variable("xs", str_s);
        auto g_str = SygusGrammarCons::mk_default_grammar(th, str_s, {&xs, 1});
        CHECK(g_str.is_well_founded());
        CHECK(g_str.has_op(smtlib::STR_CONCAT));
        CHECK(g_str.has_op(smtlib::STR_SUBSTR));
        bool found_int_nt = false;
        for (const auto& nt : g_str.nonterminals) {
            if (nt.sort->is_int_sort()) found_int_nt = true;
        }
        CHECK(found_int_nt);

        // Array (even with NO array formal parameter, well-founded via const-array!)
        auto g_arr = SygusGrammarCons::mk_default_grammar(th, arr_s, {&xi, 1});
        CHECK(g_arr.is_well_founded());
        CHECK(g_arr.has_op(smtlib::STORE));
        CHECK(g_arr.has_op(smtlib::SELECT));
        CHECK(g_arr.has_op(smtlib::CONST_SYM));

        // FiniteField
        TermVariable* xff = th.create_term_variable("xff", ff7);
        auto g_ff = SygusGrammarCons::mk_default_grammar(th, ff7, {&xff, 1});
        CHECK(g_ff.is_well_founded());
        CHECK(g_ff.has_op(smtlib::FF_ADD));
        CHECK(g_ff.has_op(smtlib::FF_MUL));

        // UF extra_funs + uninterpreted sort
        SortSymbol* u_sym = th.declare_sort("U", 0);
        Sort* u_sort = th.get_sort(u_sym, {}, {});
        Sort* u1[1] = {u_sort};
        FunctionSymbol* uf_f = th.declare_fun("uf_f", u1, u_sort);
        FunctionSymbol* uf_c = th.declare_fun("uf_c", {}, u_sort);
        TermVariable* xu = th.create_term_variable("xu", u_sort);
        GrammarConsOptions uf_opts;
        uf_opts.extra_funs = {uf_f, uf_c};
        auto g_uf = SygusGrammarCons::mk_default_grammar(th, u_sort, {&xu, 1}, uf_opts);
        CHECK(g_uf.is_well_founded());
        CHECK(g_uf.has_op("uf_f"));
        CHECK(g_uf.to_string().find("uf_c") != std::string::npos);

        // Parametric Datatype: (Pair T1 T2) and recursive (List T)
        Sort* tv0 = th.create_sort_variable("T0", 0);
        Sort* tv1 = th.create_sort_variable("T1", 1);
        SortSymbol* pair_sym = th.declare_datatype_symbol("Pair", 2);
        {
            DataTypeConstructor mk_pair;
            mk_pair.name = th.intern_string("mk_pair");
            mk_pair.selectors = {th.intern_string("fst"), th.intern_string("snd")};
            mk_pair.selector_sorts = {tv0, tv1};
            th.register_datatype_constructors(pair_sym, {tv0, tv1}, {mk_pair});
        }
        Sort* pair_args[2] = {int_s, bool_s};
        Sort* pair_ib = th.get_sort(pair_sym, {}, pair_args);
        TermVariable* xp = th.create_term_variable("xp", pair_ib);
        auto g_pair = SygusGrammarCons::mk_default_grammar(th, pair_ib, {&xp, 1});
        CHECK(g_pair.is_well_founded());
        CHECK(g_pair.has_op("mk_pair"));
        CHECK(g_pair.has_op("fst"));
        CHECK(g_pair.has_op("snd"));

        // Recursive parametric Datatype: (List T)
        SortSymbol* list_sym = th.declare_datatype_symbol("List", 1);
        Sort* list_tv_args[1] = {tv0};
        Sort* list_param_s = th.get_sort(list_sym, {}, list_tv_args);
        {
            DataTypeConstructor nil_c;
            nil_c.name = th.intern_string("nil");
            DataTypeConstructor cons_c;
            cons_c.name = th.intern_string("cons");
            cons_c.selectors = {th.intern_string("head"), th.intern_string("tail")};
            cons_c.selector_sorts = {tv0, list_param_s};
            th.register_datatype_constructors(list_sym, {tv0}, {nil_c, cons_c});
        }
        Sort* list_int_args[1] = {int_s};
        Sort* list_int = th.get_sort(list_sym, {}, list_int_args);
        auto g_list = SygusGrammarCons::mk_default_grammar(th, list_int, {});
        CHECK(g_list.is_well_founded());
        CHECK(g_list.has_op("cons"));
        CHECK(g_list.has_op("head"));
        CHECK(g_list.has_op("tail"));
        CHECK(g_list.has_op(smtlib::IS));
        CHECK(g_list.to_string().find("nil") != std::string::npos);
    }

    std::cout << "[PASS] test_grammar_cons_all_sorts\n";
    ++g_passed;
}

// -----------------------------------------------------------------------------
// Test 3: SygusGrammarNorm (define-fun expansion + redundancy elimination)
// -----------------------------------------------------------------------------
void test_grammar_norm_and_redundancy() {
    Theory th(Logics::value_of("QF_LIA"));
    Sort* int_s = th.int_sort();
    Sort* bool_s = th.bool_sort();

    // Define helper functions:
    //   (define-fun inc ((a Int)) Int (+ a 1))
    //   (define-fun my_add ((a Int) (b Int)) Int (+ a b))
    //   (define-fun drop2 ((a Int) (b Int)) Int a)
    TermVariable* da = th.create_term_variable("da", int_s);
    TermVariable* db = th.create_term_variable("db", int_s);
    TermVariable* p1[1] = {da};
    TermVariable* p2[2] = {da, db};
    FunctionSymbol* fn_inc = th.define_fun("inc", p1, int_s,
                                           mk_app(th, smtlib::PLUS, {da, th.numeral(1, int_s)}));
    FunctionSymbol* fn_add = th.define_fun("my_add", p2, int_s,
                                           mk_app(th, smtlib::PLUS, {da, db}));
    FunctionSymbol* fn_drop2 = th.define_fun("drop2", p2, int_s, da);

    // Simple algebraic rewriter for testing normalization standalone.
    RewriteFn rw = [&](Term* t) -> Term* {
        if (!t || !t->is_application()) return t;
        auto* app = t->as_app();
        std::string_view op = app->function()->name();
        if (op == smtlib::GEQ && app->num_params() == 2) {
            return mk_app(th, smtlib::LEQ, {app->param(1), app->param(0)});
        }
        if (op == smtlib::GT && app->num_params() == 2) {
            return mk_app(th, smtlib::LT, {app->param(1), app->param(0)});
        }
        if (op == smtlib::PLUS && app->num_params() == 2) {
            Term* a = app->param(0);
            Term* b = app->param(1);
            if (a->is_constant() && a->as_const()->rational().is_zero()) return b;
            if (b->is_constant() && b->as_const()->rational().is_zero()) return a;
            if (a->id() > b->id()) return th.term(app->function(), b, a);
        }
        if (op == smtlib::NOT && app->num_params() == 1) {
            Term* sub = app->param(0);
            if (sub->is_application() && sub->as_app()->function() == th.not_fun()) {
                return sub->as_app()->param(0);
            }
        }
        if (op == smtlib::ITE && app->num_params() == 3) {
            Term* c = app->param(0);
            if (c->is_application() && c->as_app()->function() == th.not_fun()) {
                return th.term(app->function(), c->as_app()->param(0), app->param(2), app->param(1));
            }
        }
        return t;
    };

    TermVariable* x = th.create_term_variable("x", int_s);
    SygusGrammar g;
    g.formal_params = {x};
    NtId nt_i = g.add_nonterminal("Start", int_s);
    NtId nt_b = g.add_nonterminal("B", bool_s);
    NtId nt_a = g.add_nonterminal("A", int_s);
    NtId nt_unused = g.add_nonterminal("Unused", int_s);

    g.add_rule(nt_a, GrammarRule::make_constant(th.numeral(5, int_s)));
    g.add_rule(nt_unused, GrammarRule::make_constant(th.numeral(9, int_s)));

    g.add_rule(nt_i, GrammarRule::make_constant(th.numeral(0, int_s)));
    g.add_rule(nt_i, GrammarRule::make_var(x));
    g.add_rule(nt_i, GrammarRule::make_op(smtlib::PLUS, {nt_i, nt_i}));
    g.add_rule(nt_i, GrammarRule::make_op(fn_add, {nt_i, nt_i}));      // expands to (+ I I) -> dup!
    g.add_rule(nt_i, GrammarRule::make_op(fn_inc, {nt_i}));            // expands to (+ slot 1) -> kept!
    g.add_rule(nt_i, GrammarRule::make_op(fn_drop2, {nt_i, nt_unused})); // expands to self-identity -> removed, makes Unused unreachable!
    g.add_rule(nt_i, GrammarRule::make_op(smtlib::MINUS, {nt_i, nt_i})); // NOT redundant!
    g.add_rule(nt_i, GrammarRule::make_op(smtlib::PLUS, {nt_i, nt_a}));
    g.add_rule(nt_i, GrammarRule::make_op(smtlib::PLUS, {nt_a, nt_i}));  // redundant with (+ I A) via rw!
    // (+ slot 0) self-identity template -> redundant!
    TermVariable* s0 = th.create_fresh_term_variable("__s", int_s);
    g.add_rule(nt_i, GrammarRule::make_template(
                         mk_app(th, smtlib::PLUS, {s0, th.numeral(0, int_s)}), {s0}, {nt_i}));
    // ite and flipped (ite (not c) t e) -> second is redundant via permutation!
    g.add_rule(nt_i, GrammarRule::make_op(th.get_ite_fun(int_s), {nt_b, nt_i, nt_i}));
    TermVariable* sb = th.create_fresh_term_variable("__sb", bool_s);
    TermVariable* st = th.create_fresh_term_variable("__st", int_s);
    TermVariable* se = th.create_fresh_term_variable("__se", int_s);
    g.add_rule(nt_i, GrammarRule::make_template(
                         th.term(th.get_ite_fun(int_s), th.mk_not(sb), st, se),
                         {sb, st, se}, {nt_b, nt_i, nt_i}));

    g.add_rule(nt_b, GrammarRule::make_constant(th.true_term()));
    g.add_rule(nt_b, GrammarRule::make_op(smtlib::LEQ, {nt_i, nt_i}));
    g.add_rule(nt_b, GrammarRule::make_op(smtlib::GEQ, {nt_i, nt_i})); // redundant with <= via perm!
    g.add_rule(nt_b, GrammarRule::make_op(smtlib::LT, {nt_i, nt_i}));
    g.add_rule(nt_b, GrammarRule::make_op(smtlib::GT, {nt_i, nt_i}));  // redundant with < via perm!
    TermVariable* sn = th.create_fresh_term_variable("__sn", bool_s);
    g.add_rule(nt_b, GrammarRule::make_template(
                         th.term(th.not_fun(), th.term(th.not_fun(), sn)), {sn}, {nt_b})); // self-id!

    // First check minimize = false still expands define-fun and keeps redundant rules.
    SygusGrammar g_nomin = g;
    auto st_nomin = SygusGrammarNorm::normalize(th, g_nomin, rw, false);
    CHECK(st_nomin.rules_expanded >= 3);
    CHECK(st_nomin.rules_removed_redundant == 0);
    CHECK(g_nomin.has_op(smtlib::GEQ));

    // Now full normalize with minimize = true.
    auto st_min = SygusGrammarNorm::normalize(th, g, rw, true);
    CHECK(st_min.rules_expanded >= 3);
    CHECK(st_min.rules_removed_redundant >= 5);
    CHECK(g.is_well_founded());
    CHECK(!g.has_op("inc"));
    CHECK(!g.has_op("my_add"));
    CHECK(!g.has_op("drop2"));
    CHECK(g.has_op(smtlib::LEQ));
    CHECK(!g.has_op(smtlib::GEQ));
    CHECK(g.has_op(smtlib::LT));
    CHECK(!g.has_op(smtlib::GT));
    CHECK(g.has_op(smtlib::MINUS));
    CHECK(g.find_nonterminal("Unused") == kInvalidNt); // Pruned after drop2 eliminated!

    // Count remaining ITE rules on Start: only 1 should survive.
    size_t ite_count = 0;
    for (const auto& r : g.nt(g.start_nt).rules) {
        if (r.kind == GrammarRule::Kind::OP_APP && r.effective_op_name() == smtlib::ITE) ++ite_count;
        if (r.kind == GrammarRule::Kind::TEMPLATE_TERM && r.payload &&
            r.payload->to_string().find("ite") != std::string::npos) {
            ++ite_count;
        }
    }
    CHECK(ite_count == 1);

    std::cout << "[PASS] test_grammar_norm_and_redundancy\n";
    ++g_passed;
}

// -----------------------------------------------------------------------------
// Test 4: Bottom-up exact size ordering, RewriteFn, FilterFn, max_size, reset
// -----------------------------------------------------------------------------
void test_enumerator_size_ordering_and_callbacks() {
    Theory th(Logics::value_of("QF_LIA"));
    Sort* int_s = th.int_sort();
    TermVariable* x = th.create_term_variable("x", int_s);
    TermVariable* vars[1] = {x};

    auto g = SygusGrammarCons::mk_default_grammar(th, int_s, vars);

    EnumOptions opts;
    opts.max_size = 5;
    SygusEnumerator en(th, g, opts);

    std::vector<Term*> first_run;
    uint32_t prev_sz = 0;
    while (Term* t = en.next()) {
        uint32_t sz = en.current_size();
        CHECK(sz >= prev_sz);
        CHECK(sz <= 5);
        prev_sz = sz;
        first_run.push_back(t);
    }
    CHECK(en.is_exhausted());
    CHECK(en.next() == nullptr);
    CHECK(first_run.size() >= 10);

    // Determinism across reset().
    en.reset();
    CHECK(!en.is_exhausted());
    std::vector<Term*> second_run;
    while (Term* t = en.next()) second_run.push_back(t);
    CHECK(first_run == second_run);

    // FilterFn (observational equivalence simulation on x in {0, 1, 2}):
    // Simple evaluator for Int terms over {0, 1, x, +, -}.
    auto eval_int = [&](const Term* t, int64_t xv) -> int64_t {
        std::function<int64_t(const Term*)> go = [&](const Term* cur) -> int64_t {
            if (cur == x) return xv;
            if (cur->is_constant()) return cur->as_const()->rational().small_num();
            if (cur->is_application()) {
                auto* app = cur->as_app();
                std::string_view op = app->function()->name();
                if (op == smtlib::PLUS) return go(app->param(0)) + go(app->param(1));
                if (op == smtlib::MINUS && app->num_params() == 2)
                    return go(app->param(0)) - go(app->param(1));
                if (op == smtlib::MINUS && app->num_params() == 1) return -go(app->param(0));
            }
            return 0;
        };
        return go(t);
    };

    SygusGrammar g_arith;
    g_arith.formal_params = {x};
    NtId s_nt = g_arith.add_nonterminal("Start", int_s);
    g_arith.add_rule(s_nt, GrammarRule::make_constant(th.numeral(0, int_s)));
    g_arith.add_rule(s_nt, GrammarRule::make_constant(th.numeral(1, int_s)));
    g_arith.add_rule(s_nt, GrammarRule::make_var(x));
    g_arith.add_rule(s_nt, GrammarRule::make_op(smtlib::PLUS, {s_nt, s_nt}));
    g_arith.add_rule(s_nt, GrammarRule::make_op(smtlib::MINUS, {s_nt, s_nt}));

    EnumOptions unfiltered_opts;
    unfiltered_opts.max_size = 5;
    SygusEnumerator en_unfilt(th, g_arith, unfiltered_opts);
    size_t unfilt_cnt = 0;
    while (en_unfilt.next()) ++unfilt_cnt;

    std::unordered_set<std::string> seen_sigs;
    EnumOptions filtered_opts;
    filtered_opts.max_size = 5;
    filtered_opts.filter = [&](NtId /*nt*/, Term* t) -> bool {
        std::string sig = std::to_string(eval_int(t, 0)) + "," +
                          std::to_string(eval_int(t, 1)) + "," +
                          std::to_string(eval_int(t, 2));
        return seen_sigs.insert(sig).second;
    };
    SygusEnumerator en_filt(th, g_arith, filtered_opts);
    size_t filt_cnt = 0;
    while (en_filt.next()) ++filt_cnt;

    CHECK(filt_cnt > 0);
    CHECK(filt_cnt < unfilt_cnt);
    CHECK(en_filt.stats().pruned_filter > 0);

    std::cout << "[PASS] test_enumerator_size_ordering_and_callbacks\n";
    ++g_passed;
}

// -----------------------------------------------------------------------------
// Test 5: Static symmetry breaking (commutativity, associativity, identities)
// -----------------------------------------------------------------------------
void test_enumerator_symmetry_breaking() {
    Theory th(Logics::all_logic());
    Sort* int_s = th.int_sort();
    Sort* bool_s = th.bool_sort();
    Sort* bv4 = th.get_bitvec_sort(4);
    Sort* str_s = th.get_string_sort();

    TermVariable* x = th.create_term_variable("x", int_s);
    TermVariable* y = th.create_term_variable("y", int_s);
    TermVariable* z = th.create_term_variable("z", int_s);

    // 5a. Commutative + Associative 3-way sum: (+ Start Start) over {x, y, z}.
    // Must generate x + y + z EXACTLY ONCE at size 5, and (+ x y) without (+ y x) at size 3!
    {
        SygusGrammar g;
        g.formal_params = {x, y, z};
        NtId s = g.add_nonterminal("Start", int_s);
        g.add_rule(s, GrammarRule::make_var(x));
        g.add_rule(s, GrammarRule::make_var(y));
        g.add_rule(s, GrammarRule::make_var(z));
        g.add_rule(s, GrammarRule::make_op(smtlib::PLUS, {s, s}));

        EnumOptions opts;
        opts.max_size = 5;
        SygusEnumerator en(th, g, opts);

        size_t size3_count = 0;
        size_t size5_xyz_count = 0;
        bool saw_xy = false;
        bool saw_yx = false;
        while (Term* t = en.next()) {
            if (en.current_size() == 3) {
                ++size3_count;
                if (t == mk_app(th, smtlib::PLUS, {x, y})) saw_xy = true;
                if (t == mk_app(th, smtlib::PLUS, {y, x})) saw_yx = true;
            }
            if (en.current_size() == 5) {
                std::unordered_map<const TermVariable*, size_t> vc;
                count_var_occurrences(t, vc);
                if (vc[x] == 1 && vc[y] == 1 && vc[z] == 1) {
                    ++size5_xyz_count;
                }
            }
        }
        CHECK(size3_count == 6); // Multisets of size 2 from 3 vars: C(3+2-1, 2) = 6
        CHECK(saw_xy);
        CHECK(!saw_yx);
        CHECK(size5_xyz_count == 1); // EXACTLY ONE canonical representation of x + y + z!
    }

    // 5b. Non-commutative associative: str.++ over {a, b, c}.
    // Must generate both (a ++ b) and (b ++ a), and ONLY left-nested ((a ++ b) ++ c), NOT (a ++ (b ++ c)).
    {
        TermVariable* sa = th.create_term_variable("sa", str_s);
        TermVariable* sb = th.create_term_variable("sb", str_s);
        SygusGrammar g;
        g.formal_params = {sa, sb};
        NtId s = g.add_nonterminal("Start", str_s);
        g.add_rule(s, GrammarRule::make_var(sa));
        g.add_rule(s, GrammarRule::make_var(sb));
        g.add_rule(s, GrammarRule::make_constant(th.string_lit("")));
        g.add_rule(s, GrammarRule::make_op(smtlib::STR_CONCAT, {s, s}));

        EnumOptions opts;
        opts.max_size = 5;
        SygusEnumerator en(th, g, opts);

        bool saw_ab = false;
        bool saw_ba = false;
        bool saw_left_nested = false;
        bool saw_right_nested = false;
        bool saw_empty_concat = false;
        Term* empty_s = th.string_lit("");
        while (Term* t = en.next()) {
            if (t == mk_app(th, smtlib::STR_CONCAT, {sa, sb})) saw_ab = true;
            if (t == mk_app(th, smtlib::STR_CONCAT, {sb, sa})) saw_ba = true;
            if (t->is_application() && t->as_app()->function()->name() == smtlib::STR_CONCAT) {
                Term* p0 = t->as_app()->param(0);
                Term* p1 = t->as_app()->param(1);
                if (p0 == empty_s || p1 == empty_s) saw_empty_concat = true;
                if (p0->is_application() && p0->as_app()->function()->name() == smtlib::STR_CONCAT) {
                    saw_left_nested = true;
                }
                if (p1->is_application() && p1->as_app()->function()->name() == smtlib::STR_CONCAT) {
                    saw_right_nested = true;
                }
            }
        }
        CHECK(saw_ab);
        CHECK(saw_ba);
        CHECK(saw_left_nested);
        CHECK(!saw_right_nested);
        CHECK(!saw_empty_concat);
    }

    // 5c. Trivial identities skipped: x - x, x = x, x + 0, x * 0, x * 1,
    //     bvand(x, 0), ite(c, t, t), not(not(x)), (- (- x)).
    {
        SygusGrammar g;
        g.formal_params = {x};
        NtId s = g.add_nonterminal("Start", int_s);
        NtId b = g.add_nonterminal("B", bool_s);
        g.add_rule(s, GrammarRule::make_constant(th.numeral(0, int_s)));
        g.add_rule(s, GrammarRule::make_constant(th.numeral(1, int_s)));
        g.add_rule(s, GrammarRule::make_var(x));
        g.add_rule(s, GrammarRule::make_op(smtlib::PLUS, {s, s}));
        g.add_rule(s, GrammarRule::make_op(smtlib::MINUS, {s, s}));
        g.add_rule(s, GrammarRule::make_op(smtlib::MINUS, {s}));
        g.add_rule(s, GrammarRule::make_op(smtlib::MUL, {s, s}));
        g.add_rule(s, GrammarRule::make_op(th.get_ite_fun(int_s), {b, s, s}));
        g.add_rule(b, GrammarRule::make_constant(th.true_term()));
        g.add_rule(b, GrammarRule::make_op(th.get_equals_fun(int_s), {s, s}));
        g.add_rule(b, GrammarRule::make_op(th.not_fun(), {b}));

        EnumOptions opts;
        opts.max_size = 5;
        SygusEnumerator en(th, g, opts);

        Term* zero = th.numeral(0, int_s);
        Term* one = th.numeral(1, int_s);
        Term* x_minus_x = mk_app(th, smtlib::MINUS, {x, x});
        Term* x_plus_0 = mk_app(th, smtlib::PLUS, {x, zero});
        Term* zero_plus_x = mk_app(th, smtlib::PLUS, {zero, x});
        Term* x_mul_0 = mk_app(th, smtlib::MUL, {x, zero});
        Term* x_mul_1 = mk_app(th, smtlib::MUL, {x, one});
        Term* neg_neg_x = mk_app(th, smtlib::MINUS, {mk_app(th, smtlib::MINUS, {x})});

        while (Term* t = en.next()) {
            CHECK(t != x_minus_x);
            CHECK(t != x_plus_0);
            CHECK(t != zero_plus_x);
            CHECK(t != x_mul_0);
            CHECK(t != x_mul_1);
            CHECK(t != neg_neg_x);
            if (t->is_application() && t->as_app()->function()->name() == smtlib::ITE) {
                CHECK(t->as_app()->param(1) != t->as_app()->param(2));
            }
        }
        // Check B cache as well: no (= x x) and no (not (not ...)).
        Term* x_eq_x = th.term(th.get_equals_fun(int_s), x, x);
        for (Term* bt : en.cached_terms(b)) {
            CHECK(bt != x_eq_x);
            if (bt->is_application() && bt->as_app()->function() == th.not_fun()) {
                Term* inner = bt->as_app()->param(0);
                CHECK(!(inner->is_application() && inner->as_app()->function() == th.not_fun()));
            }
        }
        CHECK(en.stats().pruned_symmetry > 0);
    }

    // 5d. BV trivial identities: bvand(x, 0) skipped when symmetry breaking enabled.
    {
        TermVariable* bx = th.create_term_variable("bx", bv4);
        Term* bv0 = th.bitvec_const(BigInt::zero(), 4);
        SygusGrammar g;
        g.formal_params = {bx};
        NtId s = g.add_nonterminal("Start", bv4);
        g.add_rule(s, GrammarRule::make_constant(bv0));
        g.add_rule(s, GrammarRule::make_var(bx));
        g.add_rule(s, GrammarRule::make_op(smtlib::BVAND, {s, s}));

        EnumOptions opts_sb;
        opts_sb.max_size = 3;
        SygusEnumerator en_sb(th, g, opts_sb);
        Term* bvand_0 = mk_app(th, smtlib::BVAND, {bv0, bx});
        Term* bvand_0_r = mk_app(th, smtlib::BVAND, {bx, bv0});
        while (Term* t = en_sb.next()) {
            CHECK(t != bvand_0 && t != bvand_0_r);
        }

        // With symmetry breaking disabled, bvand(0, bx) IS emitted.
        EnumOptions opts_nosb;
        opts_nosb.enable_symmetry_breaking = false;
        opts_nosb.max_size = 3;
        SygusEnumerator en_nosb(th, g, opts_nosb);
        bool saw_bvand0 = false;
        while (Term* t = en_nosb.next()) {
            if (t == bvand_0 || t == bvand_0_r) saw_bvand0 = true;
        }
        CHECK(saw_bvand0);
    }

    // 5e. Soundness on restricted/template grammars: NEVER prune an identity whose simplified
    //     target is NOT already producible in lhs_nt!
    {
        // (Start Int (x (- Start Start))) — no `0` rule; (- x x) MUST be enumerated!
        SygusGrammar g_nozero;
        g_nozero.formal_params = {x};
        NtId s = g_nozero.add_nonterminal("Start", int_s);
        g_nozero.add_rule(s, GrammarRule::make_var(x));
        g_nozero.add_rule(s, GrammarRule::make_op(smtlib::MINUS, {s, s}));

        EnumOptions opts;
        opts.max_size = 3;
        SygusEnumerator en(th, g_nozero, opts);
        Term* x_minus_x = mk_app(th, smtlib::MINUS, {x, x});
        bool saw_x_minus_x = false;
        while (Term* t = en.next()) {
            if (t == x_minus_x) saw_x_minus_x = true;
        }
        CHECK(saw_x_minus_x);
    }
    {
        // (Start Int ((+ X C))) (X Int (x y)) (C Int (0 1)) — (+ x 0) and (+ y 0) MUST NOT be pruned!
        SygusGrammar g_tmpl;
        g_tmpl.formal_params = {x, y};
        NtId s = g_tmpl.add_nonterminal("Start", int_s);
        NtId nx = g_tmpl.add_nonterminal("X", int_s);
        NtId nc = g_tmpl.add_nonterminal("C", int_s);
        g_tmpl.add_rule(s, GrammarRule::make_op(smtlib::PLUS, {nx, nc}));
        g_tmpl.add_rule(nx, GrammarRule::make_var(x));
        g_tmpl.add_rule(nx, GrammarRule::make_var(y));
        g_tmpl.add_rule(nc, GrammarRule::make_constant(th.numeral(0, int_s)));
        g_tmpl.add_rule(nc, GrammarRule::make_constant(th.numeral(1, int_s)));

        SygusEnumerator en(th, g_tmpl);
        std::vector<Term*> terms;
        while (Term* t = en.next()) terms.push_back(t);
        CHECK(en.is_exhausted());
        CHECK(terms.size() == 4); // (+ x 0), (+ x 1), (+ y 0), (+ y 1)
    }
    {
        // (Start Int ((+ P C))) (P Int ((* C X))) (X Int (x)) (C Int (0 1))
        SygusGrammar g_lin;
        g_lin.formal_params = {x};
        NtId s = g_lin.add_nonterminal("Start", int_s);
        NtId np = g_lin.add_nonterminal("P", int_s);
        NtId nx = g_lin.add_nonterminal("X", int_s);
        NtId nc = g_lin.add_nonterminal("C", int_s);
        g_lin.add_rule(s, GrammarRule::make_op(smtlib::PLUS, {np, nc}));
        g_lin.add_rule(np, GrammarRule::make_op(smtlib::MUL, {nc, nx}));
        g_lin.add_rule(nx, GrammarRule::make_var(x));
        g_lin.add_rule(nc, GrammarRule::make_constant(th.numeral(0, int_s)));
        g_lin.add_rule(nc, GrammarRule::make_constant(th.numeral(1, int_s)));

        SygusEnumerator en(th, g_lin);
        std::vector<Term*> terms;
        while (Term* t = en.next()) terms.push_back(t);
        CHECK(en.is_exhausted());
        CHECK(terms.size() == 4); // (+ (* 0 x) 0), (+ (* 0 x) 1), (+ (* 1 x) 0), (+ (* 1 x) 1)
    }
    {
        // (B Bool ((= X X))) (X Int (x)) — no `true` rule; (= x x) MUST be enumerated!
        SygusGrammar g_eq;
        g_eq.formal_params = {x};
        NtId nb = g_eq.add_nonterminal("B", bool_s);
        NtId nx = g_eq.add_nonterminal("X", int_s);
        g_eq.add_rule(nb, GrammarRule::make_op(th.get_equals_fun(int_s), {nx, nx}));
        g_eq.add_rule(nx, GrammarRule::make_var(x));

        SygusEnumerator en(th, g_eq);
        Term* t = en.next();
        CHECK(t == th.term(th.get_equals_fun(int_s), x, x));
        CHECK(en.next() == nullptr);
    }

    std::cout << "[PASS] test_enumerator_symmetry_breaking\n";
    ++g_passed;
}

// -----------------------------------------------------------------------------
// Test 6: Exact finite-grammar exhaustion & mutual-recursion re-entrancy guard
// -----------------------------------------------------------------------------
void test_enumerator_finite_exhaustion_and_mutual_recursion() {
    Theory th(Logics::value_of("QF_LIA"));
    Sort* int_s = th.int_sort();
    Sort* bool_s = th.bool_sort();
    TermVariable* x = th.create_term_variable("x", int_s);
    TermVariable* y = th.create_term_variable("y", int_s);

    // 6a. Acyclic finite grammar with a size gap (size 1, gap at 2, terms at 3, then exhausted!).
    {
        SygusGrammar g;
        g.formal_params = {x, y};
        NtId start = g.add_nonterminal("Start", int_s);
        NtId leaf = g.add_nonterminal("Leaf", int_s);
        g.add_rule(start, GrammarRule::make_constant(th.numeral(0, int_s)));
        g.add_rule(start, GrammarRule::make_constant(th.numeral(1, int_s)));
        g.add_rule(start, GrammarRule::make_op(smtlib::PLUS, {leaf, leaf}));
        g.add_rule(leaf, GrammarRule::make_var(x));
        g.add_rule(leaf, GrammarRule::make_var(y));

        CHECK(g.is_finite());
        // No max_size limit: must still terminate cleanly!
        SygusEnumerator en(th, g);
        std::vector<Term*> terms;
        while (Term* t = en.next()) terms.push_back(t);
        CHECK(en.is_exhausted());
        // Size 1: 0, 1 (2 terms); Size 3: (+ x x), (+ x y), (+ y y) (3 terms) => total 5!
        CHECK(terms.size() == 5);
    }

    // 6b. Cyclic grammar saturating under rewriter: B -> p | (not B) with not(not(t)) -> t.
    {
        TermVariable* p = th.create_term_variable("p", bool_s);
        SygusGrammar g;
        g.formal_params = {p};
        NtId b = g.add_nonterminal("B", bool_s);
        g.add_rule(b, GrammarRule::make_var(p));
        g.add_rule(b, GrammarRule::make_op(th.not_fun(), {b}));

        EnumOptions opts;
        opts.rewriter = [&](Term* t) -> Term* {
            if (t->is_application() && t->as_app()->function() == th.not_fun()) {
                Term* sub = t->as_app()->param(0);
                if (sub->is_application() && sub->as_app()->function() == th.not_fun()) {
                    return sub->as_app()->param(0);
                }
            }
            return t;
        };
        SygusEnumerator en(th, g, opts);
        std::vector<Term*> terms;
        while (Term* t = en.next()) terms.push_back(t);
        CHECK(en.is_exhausted());
        CHECK(terms.size() == 2); // p and (not p)
    }

    // 6c. Cyclic Bool grammar saturating to all 4 unary boolean functions {p, !p, false, true}.
    {
        TermVariable* p = th.create_term_variable("p", bool_s);
        SygusGrammar g;
        g.formal_params = {p};
        NtId b = g.add_nonterminal("B", bool_s);
        g.add_rule(b, GrammarRule::make_var(p));
        g.add_rule(b, GrammarRule::make_op(th.not_fun(), {b}));
        g.add_rule(b, GrammarRule::make_op(th.and_fun(), {b, b}));

        // Full unary boolean canonicalizer over {p, !p, false, true} (truth table on p in {0, 1}).
        auto truth_mask = [&](const Term* t) -> uint8_t {
            std::function<uint8_t(const Term*)> go = [&](const Term* cur) -> uint8_t {
                if (cur == th.false_term()) return 0b00;
                if (cur == th.true_term()) return 0b11;
                if (cur == p) return 0b10;
                if (cur->is_application()) {
                    auto* app = cur->as_app();
                    if (app->function() == th.not_fun()) return (~go(app->param(0))) & 0b11;
                    if (app->function() == th.and_fun()) return go(app->param(0)) & go(app->param(1));
                }
                return 0;
            };
            return go(t);
        };

        EnumOptions opts;
        opts.rewriter = [&](Term* t) -> Term* {
            switch (truth_mask(t)) {
                case 0b00: return th.false_term();
                case 0b11: return th.true_term();
                case 0b10: return p;
                case 0b01: return th.term(th.not_fun(), p);
                default: return t;
            }
        };
        SygusEnumerator en(th, g, opts);
        std::vector<Term*> terms;
        while (Term* t = en.next()) terms.push_back(t);
        CHECK(en.is_exhausted());
        CHECK(terms.size() == 4);
    }

    // 6d. Unproductive grammar immediately returns nullptr.
    {
        SygusGrammar g;
        NtId s = g.add_nonterminal("S", int_s);
        g.add_rule(s, GrammarRule::make_op(smtlib::PLUS, {s, s}));
        SygusEnumerator en(th, g);
        CHECK(en.next() == nullptr);
        CHECK(en.is_exhausted());
    }

    // 6e. Weight-0 mutual recursion cycle A -> 0 | B(w=0), B -> 1 | A(w=0) must not hang!
    {
        SygusGrammar g;
        NtId a = g.add_nonterminal("A", int_s);
        NtId b = g.add_nonterminal("B", int_s);
        g.add_rule(a, GrammarRule::make_constant(th.numeral(0, int_s), 1));
        g.add_rule(a, GrammarRule::make_chain(th, int_s, b, 0));
        g.add_rule(b, GrammarRule::make_constant(th.numeral(1, int_s), 1));
        g.add_rule(b, GrammarRule::make_chain(th, int_s, a, 0));

        SygusEnumerator en(th, g);
        std::vector<Term*> terms;
        while (Term* t = en.next()) terms.push_back(t);
        CHECK(en.is_exhausted());
        CHECK(terms.size() == 2); // 0 and 1 at size 1
    }

    std::cout << "[PASS] test_enumerator_finite_exhaustion_and_mutual_recursion\n";
    ++g_passed;
}

// -----------------------------------------------------------------------------
// Test 7: ANY_CONSTANT in both hole mode and concrete mode
// -----------------------------------------------------------------------------
void test_enumerator_any_constant() {
    Theory th(Logics::all_logic());
    Sort* int_s = th.int_sort();
    Sort* bool_s = th.bool_sort();
    Sort* bv2 = th.get_bitvec_sort(2);
    Sort* ff5 = th.get_finite_field_sort(BigInt(5));

    // 7a. Hole mode (enum_any_const_holes = true) including name collision guard (formal param "c_0")
    //     and independent fresh holes in (ite (<= x c_k) c_m c_n).
    {
        TermVariable* collision_param = th.create_term_variable("c_0", int_s);
        SygusGrammar g;
        g.formal_params = {collision_param};
        NtId s = g.add_nonterminal("Start", int_s);
        NtId b = g.add_nonterminal("B", bool_s);
        g.add_rule(s, GrammarRule::make_var(collision_param));
        g.add_rule(s, GrammarRule::make_any_constant());
        g.add_rule(s, GrammarRule::make_op(smtlib::PLUS, {s, s}));
        g.add_rule(s, GrammarRule::make_op(th.get_ite_fun(int_s), {b, s, s}));
        g.add_rule(b, GrammarRule::make_op(smtlib::LEQ, {s, s}));

        EnumOptions opts;
        opts.enum_any_const_holes = true;
        opts.max_size = 6;
        SygusEnumerator en(th, g, opts);

        bool saw_single_hole = false;
        bool saw_param_plus_hole = false;
        bool saw_ite_three_distinct_holes = false;
        while (Term* t = en.next()) {
            auto holes = en.collect_any_const_holes(t);
            for (TermVariable* h : holes) {
                CHECK(h != collision_param); // Never collides with user formal param "c_0"!
                CHECK(en.is_any_const_hole(h));
            }
            if (en.current_size() == 1 && holes.size() == 1 && t == holes[0]) {
                saw_single_hole = true;
            }
            if (en.current_size() == 3 && t->is_application() &&
                t->as_app()->function()->name() == smtlib::PLUS && holes.size() == 1) {
                saw_param_plus_hole = true;
            }
            if (t->is_application() && t->as_app()->function()->name() == smtlib::ITE &&
                holes.size() == 3) {
                // Verify all 3 holes are distinct variables!
                CHECK(holes[0] != holes[1] && holes[0] != holes[2] && holes[1] != holes[2]);
                saw_ite_three_distinct_holes = true;
            }
        }
        CHECK(saw_single_hole);
        CHECK(saw_param_plus_hole);
        CHECK(saw_ite_three_distinct_holes);
    }

    // 7b. Concrete mode (enum_any_const_holes = false) on Int with configurable per-size budget.
    {
        SygusGrammar g;
        NtId s = g.add_nonterminal("Start", int_s);
        g.add_rule(s, GrammarRule::make_any_constant());

        EnumOptions opts;
        opts.enum_any_const_holes = false;
        opts.any_const_per_size_budget = 3;
        opts.max_size = 3; // sizes 1, 2, 3 => 3 * 3 = 9 concrete integers
        SygusEnumerator en(th, g, opts);

        std::vector<int64_t> vals;
        while (Term* t = en.next()) {
            CHECK(t->is_constant());
            vals.push_back(t->as_const()->rational().small_num());
        }
        CHECK(vals.size() == 9);
        CHECK(vals[0] == 0 && vals[1] == 1 && vals[2] == -1);
    }

    // 7c. Concrete mode on finite BitVec(2) and BitVec(4): zero duplicate waste across budgets.
    {
        SygusGrammar g;
        NtId s = g.add_nonterminal("Start", bv2);
        g.add_rule(s, GrammarRule::make_any_constant());

        EnumOptions opts;
        opts.enum_any_const_holes = false;
        opts.any_const_per_size_budget = 2;
        SygusEnumerator en(th, g, opts);

        std::unordered_set<uint64_t> bv_vals;
        uint32_t max_seen_size = 0;
        while (Term* t = en.next()) {
            CHECK(t->is_constant() && t->as_const()->is_bitvec());
            CHECK(bv_vals.insert(t->as_const()->as_bigint().to_u64()).second);
            max_seen_size = std::max(max_seen_size, en.current_size());
        }
        CHECK(en.is_exhausted());
        CHECK(bv_vals.size() == 4);
        CHECK(max_seen_size == 2); // 2 per size => 4 values across sizes 1 and 2 with 0 duplicates!
    }
    {
        Sort* bv4 = th.get_bitvec_sort(4);
        SygusGrammar g;
        NtId s = g.add_nonterminal("Start", bv4);
        g.add_rule(s, GrammarRule::make_any_constant());

        EnumOptions opts;
        opts.enum_any_const_holes = false;
        opts.any_const_per_size_budget = 4;
        SygusEnumerator en(th, g, opts);

        std::unordered_set<uint64_t> bv_vals;
        uint32_t max_seen_size = 0;
        while (Term* t = en.next()) {
            CHECK(t->is_constant() && t->as_const()->is_bitvec());
            CHECK(bv_vals.insert(t->as_const()->as_bigint().to_u64()).second);
            max_seen_size = std::max(max_seen_size, en.current_size());
        }
        CHECK(en.is_exhausted());
        CHECK(bv_vals.size() == 16);
        CHECK(max_seen_size == 4); // 4 per size => 16 distinct values across sizes 1..4!
    }

    // 7e. Two SygusEnumerator instances sharing the same Theory& MUST produce disjoint
    //     AnyConstant hole TermVariable* pointers (and disjoint from external variables).
    {
        TermVariable* ext_c0 = th.create_term_variable("c_0", int_s);
        SygusGrammar g;
        NtId s = g.add_nonterminal("Start", int_s);
        g.add_rule(s, GrammarRule::make_any_constant());
        g.add_rule(s, GrammarRule::make_op(smtlib::PLUS, {s, s}));

        EnumOptions opts;
        opts.enum_any_const_holes = true;
        opts.max_size = 3;
        SygusEnumerator en1(th, g, opts);
        SygusEnumerator en2(th, g, opts);

        std::unordered_set<const TermVariable*> holes1;
        while (Term* t = en1.next()) {
            for (TermVariable* h : en1.collect_any_const_holes(t)) {
                CHECK(h != ext_c0);
                holes1.insert(h);
            }
        }
        CHECK(!holes1.empty());
        size_t holes2_cnt = 0;
        while (Term* t = en2.next()) {
            for (TermVariable* h : en2.collect_any_const_holes(t)) {
                CHECK(h != ext_c0);
                CHECK(holes1.count(h) == 0);
                ++holes2_cnt;
            }
        }
        CHECK(holes2_cnt > 0);
    }

    // 7d. Concrete mode on FiniteField(5) exhausts cleanly after 5 values {0..4}.
    {
        SygusGrammar g;
        NtId s = g.add_nonterminal("Start", ff5);
        g.add_rule(s, GrammarRule::make_any_constant());

        EnumOptions opts;
        opts.enum_any_const_holes = false;
        opts.any_const_per_size_budget = 2;
        SygusEnumerator en(th, g, opts);

        std::unordered_set<uint64_t> ff_vals;
        while (Term* t = en.next()) {
            CHECK(t->is_constant() && t->as_const()->is_finite_field());
            ff_vals.insert(t->as_const()->as_bigint().to_u64());
        }
        CHECK(en.is_exhausted());
        CHECK(ff_vals.size() == 5);
    }

    std::cout << "[PASS] test_enumerator_any_constant\n";
    ++g_passed;
}

// -----------------------------------------------------------------------------
// Test 8: Shape mode (linear distinct fresh holes z_0, z_1, ...) & top exclusions
// -----------------------------------------------------------------------------
void test_enumerator_shape_mode_and_top_exclusions() {
    Theory th(Logics::value_of("QF_LIA"));
    Sort* int_s = th.int_sort();
    Sort* bool_s = th.bool_sort();
    TermVariable* x = th.create_term_variable("x", int_s);

    // 8a. Shape mode on Start -> 0 | x | (+ Start Start) | (- Start Start) | (ite B Start Start),
    //     B -> true | (<= Start Start).
    {
        SygusGrammar g;
        g.formal_params = {x};
        NtId s = g.add_nonterminal("Start", int_s);
        NtId b = g.add_nonterminal("B", bool_s);
        g.add_rule(s, GrammarRule::make_constant(th.numeral(0, int_s)));
        g.add_rule(s, GrammarRule::make_var(x));
        g.add_rule(s, GrammarRule::make_op(smtlib::PLUS, {s, s}));
        g.add_rule(s, GrammarRule::make_op(smtlib::MINUS, {s, s}));
        g.add_rule(s, GrammarRule::make_op(th.get_ite_fun(int_s), {b, s, s}));
        g.add_rule(b, GrammarRule::make_constant(th.true_term()));
        g.add_rule(b, GrammarRule::make_op(smtlib::LEQ, {s, s}));

        EnumOptions opts;
        opts.enum_shapes = true;
        opts.max_size = 5;
        SygusEnumerator en(th, g, opts);

        bool saw_leaf_shape = false;
        bool saw_plus_shape = false;
        bool saw_minus_shape = false;
        bool saw_ite_shape = false;
        size_t total = 0;
        while (Term* t = en.next()) {
            ++total;
            // Verify strict linearity: every shape hole appears EXACTLY ONCE in the AST!
            std::unordered_map<const TermVariable*, size_t> occ;
            count_var_occurrences(t, occ);
            auto holes = en.collect_shape_holes(t);
            CHECK(!holes.empty());
            for (TermVariable* h : holes) {
                CHECK(en.is_shape_hole(h));
                CHECK(h->name().starts_with("z_"));
                CHECK(occ[h] == 1); // Strictly linear!
            }

            if (en.current_size() == 1 && t->is_variable()) {
                saw_leaf_shape = true;
                CHECK(en.shape_hole_nt(t->as_var()) == s);
            }
            if (t->is_application()) {
                std::string_view op = t->as_app()->function()->name();
                if (op == smtlib::PLUS && en.current_size() == 3) {
                    saw_plus_shape = true;
                    CHECK(holes.size() == 2);
                    CHECK(en.shape_hole_nt(holes[0]) == s);
                    CHECK(en.shape_hole_nt(holes[1]) == s);
                }
                if (op == smtlib::MINUS && en.current_size() == 3) {
                    saw_minus_shape = true;
                    CHECK(holes.size() == 2);
                }
                if (op == smtlib::ITE && en.current_size() == 4) {
                    saw_ite_shape = true;
                    CHECK(holes.size() == 3);
                    CHECK(en.shape_hole_nt(holes[0]) == b);
                    CHECK(en.shape_hole_nt(holes[1]) == s);
                    CHECK(en.shape_hole_nt(holes[2]) == s);
                }
            }
        }
        CHECK(total >= 5);
        CHECK(saw_leaf_shape);
        CHECK(saw_plus_shape);
        CHECK(saw_minus_shape);
        CHECK(saw_ite_shape);
    }

    // 8b. Finite grammar in Shape mode terminates cleanly.
    {
        SygusGrammar g;
        NtId s = g.add_nonterminal("Start", int_s);
        NtId leaf = g.add_nonterminal("Leaf", int_s);
        g.add_rule(s, GrammarRule::make_op(smtlib::PLUS, {leaf, leaf}));
        g.add_rule(leaf, GrammarRule::make_constant(th.numeral(0, int_s)));
        g.add_rule(leaf, GrammarRule::make_var(x));

        EnumOptions opts;
        opts.enum_shapes = true;
        SygusEnumerator en(th, g, opts);
        std::vector<Term*> shapes;
        while (Term* t = en.next()) shapes.push_back(t);
        CHECK(en.is_exhausted());
        CHECK(shapes.size() == 2); // z_0 (size 1) and (+ z_a z_b) (size 3)
    }

    // 8c. Top-level operator exclusion (e.g., excluding ITE at top level of PBE leaf enumerators).
    {
        SygusGrammar g;
        g.formal_params = {x};
        NtId s = g.add_nonterminal("Start", int_s);
        NtId b = g.add_nonterminal("B", bool_s);
        g.add_rule(s, GrammarRule::make_constant(th.numeral(0, int_s)));
        g.add_rule(s, GrammarRule::make_var(x));
        g.add_rule(s, GrammarRule::make_op(th.get_ite_fun(int_s), {b, s, s}));
        g.add_rule(b, GrammarRule::make_op(smtlib::LEQ, {s, s}));

        EnumOptions opts;
        opts.excluded_top_ops = {smtlib::ITE};
        SygusEnumerator en(th, g, opts);
        std::vector<Term*> terms;
        while (Term* t = en.next()) {
            CHECK(!term_contains_subterm_str(t, "ite"));
            terms.push_back(t);
        }
        CHECK(en.is_exhausted());
        CHECK(terms.size() == 2); // Only 0 and x, then cleanly exhausted!
    }

    // 8d. Top-level rule index exclusion keeps non-excluded recursive rules working.
    {
        SygusGrammar g;
        g.formal_params = {x};
        NtId s = g.add_nonterminal("Start", int_s);
        NtId b = g.add_nonterminal("B", bool_s);
        g.add_rule(s, GrammarRule::make_constant(th.numeral(1, int_s)));            // idx 0
        g.add_rule(s, GrammarRule::make_var(x));                                  // idx 1
        g.add_rule(s, GrammarRule::make_op(smtlib::PLUS, {s, s}));                // idx 2
        g.add_rule(s, GrammarRule::make_op(th.get_ite_fun(int_s), {b, s, s}));    // idx 3
        g.add_rule(b, GrammarRule::make_op(smtlib::LEQ, {s, s}));

        EnumOptions opts;
        opts.excluded_top_rules = {3};
        opts.max_size = 5;
        // Also verify stateful FilterFn (observational-equivalence style) is never queried twice
        // for the same term when top_master_ and masters_[start_nt] both run.
        std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_in_filter;
        opts.filter = [&](NtId nt, Term* t) -> bool {
            if (nt == s) {
                CHECK(seen_in_filter.insert(t).second);
            }
            return true;
        };
        SygusEnumerator en(th, g, opts);
        bool saw_plus = false;
        while (Term* t = en.next()) {
            if (t->is_application()) {
                CHECK(t->as_app()->function()->name() != smtlib::ITE);
                if (t->as_app()->function()->name() == smtlib::PLUS) saw_plus = true;
            }
        }
        CHECK(saw_plus);
    }

    // 8e. Two Shape-mode SygusEnumerator instances sharing the same Theory& MUST produce
    //     strictly disjoint Shape hole TermVariable* pointers.
    {
        SygusGrammar g;
        NtId s = g.add_nonterminal("Start", int_s);
        g.add_rule(s, GrammarRule::make_constant(th.numeral(0, int_s)));
        g.add_rule(s, GrammarRule::make_op(smtlib::PLUS, {s, s}));

        EnumOptions opts;
        opts.enum_shapes = true;
        opts.max_size = 3;
        SygusEnumerator en1(th, g, opts);
        SygusEnumerator en2(th, g, opts);

        std::unordered_set<const TermVariable*> sh1;
        while (Term* t = en1.next()) {
            for (TermVariable* h : en1.collect_shape_holes(t)) sh1.insert(h);
        }
        CHECK(!sh1.empty());
        size_t sh2_cnt = 0;
        while (Term* t = en2.next()) {
            for (TermVariable* h : en2.collect_shape_holes(t)) {
                CHECK(sh1.count(h) == 0);
                ++sh2_cnt;
            }
        }
        CHECK(sh2_cnt > 0);
    }

    std::cout << "[PASS] test_enumerator_shape_mode_and_top_exclusions\n";
    ++g_passed;
}

} // namespace

int run_sygus_grammar_enum_tests() {
    test_grammar_ir_and_helpers();
    test_grammar_cons_all_sorts();
    test_grammar_norm_and_redundancy();
    test_enumerator_size_ordering_and_callbacks();
    test_enumerator_symmetry_breaking();
    test_enumerator_finite_exhaustion_and_mutual_recursion();
    test_enumerator_any_constant();
    test_enumerator_shape_mode_and_top_exclusions();
    std::cout << "All " << g_passed << " SyGuS grammar & enumerator unit tests passed.\n";
    return 0;
}
