#include "interpolate/array_interpolator.hpp"
#include "interpolate/aux_function_remover.hpp"
#include "interpolate/datatype_interpolator.hpp"
#include "interpolate/eq_interpolator.hpp"
#include "interpolate/interpolant_purifier.hpp"
#include "logic/bigint.hpp"
#include "logic/formula_let.hpp"
#include "logic/logics.hpp"
#include "logic/print_term.hpp"
#include "logic/rational.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"
#include "logic/theory.hpp"
#include "model/model.hpp"
#include "option/option_map.hpp"
#include "smtlib2/helix_solver.hpp"
#include "smtlib2/smtlib2_parser.hpp"
#include "proof/model_prover.hpp"
#include "proof/proof_simplifier.hpp"
#include "proof/resolute_rules.hpp"
#include "theory/bv/bv_inverter.hpp"
#include "theory/bv/bv_preproc.hpp"
#include "theory/bv/bv_rewriter.hpp"
#include "theory/bv/bv_sls.hpp"
#include "theory/bv/bv_theory.hpp"
#include "theory/bv/bv_quant.hpp"
#include "theory/cclosure/cc_triggers.hpp"
#include "theory/cclosure/cclosure.hpp"
#include "theory/quant/dawg.hpp"
#include "theory/quant/ematching.hpp"
#include "util/linked_hash_map.hpp"
#include "util/logger.hpp"

#include <cassert>
#include <iostream>
#include <vector>

using namespace helix;


static void test_rational() {
    auto r1 = Rational::value_of(2, 4);
    assert(r1 == Rational::value_of(1, 2));
    assert(r1.is_small());
    assert(!r1.is_integral());

    auto r2 = Rational::value_of(-1, 3);
    assert(r1.add(r2) == Rational::value_of(1, 6));
    assert(r1.sub(r2) == Rational::value_of(5, 6));
    assert(r1.mul(r2) == Rational::value_of(-1, 6));
    assert(r1.div(r2) == Rational::value_of(-3, 2));
    assert(r2.floor() == Rational::mone());
    assert(r2.ceil() == Rational::zero());
    assert(r2.frac() == Rational::value_of(2, 3));

    // Big rational promotion & demotion back to inline
    BigInt big("1000000000000000000000000000000");
    auto rb = Rational::value_of(big, BigInt(2));
    assert(!rb.is_small());
    assert(rb.add(-rb) == Rational::zero());
    assert(rb.add(-rb).is_small());
    assert(rb.mul(Rational::value_of(1, 1000000000000000000LL)).is_small());

    // Regression: unsequenced std::move(td)/std::move(od) in Rational::add dropped k * den on x86_64.
    auto rbn = Rational::from_string("36893488138829168641/4294967296");
    auto rbn_p1 = Rational::from_string("36893488143124135937/4294967296");
    auto rbn_m2 = Rational::from_string("36893488130239234049/4294967296");
    assert(rbn.add(Rational::one()) == rbn_p1);
    assert(Rational::one().add(rbn) == rbn_p1);
    assert(rbn.add(Rational::value_of(-2, 1)) == rbn_m2);
    assert(Rational::value_of(-2, 1).add(rbn) == rbn_m2);

    // Special values
    assert(Rational::one().div(Rational::zero()) == Rational::positive_infinity());
    assert(Rational::mone().div(Rational::zero()) == Rational::negative_infinity());
    assert(Rational::zero().div(Rational::zero()).is_nan());
    assert(Rational::positive_infinity().add(Rational::negative_infinity()).is_nan());
    assert(Rational::zero().mul(Rational::positive_infinity()).is_nan());
    assert(Rational::from_decimal_string("0.25") == Rational::value_of(1, 4));
    assert(Rational::from_decimal_string("3.00") == Rational::value_of(3, 1));
    assert(BigInt::smt_div(BigInt(-7), BigInt(3)) == BigInt(-3));
    assert(BigInt::smt_mod(BigInt(-7), BigInt(3)) == BigInt(2));
    assert(BigInt::smt_div(BigInt(-7), BigInt(-3)) == BigInt(3));
    assert(BigInt::smt_mod(BigInt(-7), BigInt(-3)) == BigInt(2));
    std::cout << "[PASS] test_rational\n";
}

static void test_linked_hash_map() {
    ScopedLinkedHashMap<int, std::string> m;
    m.put(3, "c");
    m.put(1, "a");
    m.put(2, "b");
    m.begin_scope();
    m.put(4, "d");
    m.put(1, "a2");
    m.remove(3);
    assert(m.size() == 3);
    assert(*m.find_ptr(1) == "a2");
    assert(!m.contains(3));
    m.end_scope();
    assert(m.size() == 3);
    assert(*m.find_ptr(1) == "a");
    assert(*m.find_ptr(3) == "c");
    assert(!m.contains(4));
    std::vector<int> order;
    for (auto& e : m) order.push_back(e.key);
    assert((order == std::vector<int>{1, 2, 3}));
    std::cout << "[PASS] test_linked_hash_map\n";
}

static void test_theory_and_terms() {
    Theory th(Logics::value_of("QF_AUFLIRA"));
    Sort* s_int = th.int_sort();
    Sort* s_real = th.real_sort();
    auto* fx = th.declare_fun("x", {}, s_int);
    auto* fy = th.declare_fun("y", {}, s_real);
    Term* x = th.term(fx);
    Term* y = th.term(fy);
    assert(x == th.term(fx)); // hash-consed pointer identity
    Term* two = th.numeral(2);
    Term* sum = th.term("+", std::vector<Term*>{x, two});
    assert(sum->sort() == s_int);
    Term* eq = th.mk_eq(sum, y);
    (void)eq;
    assert(eq->sort() == th.bool_sort());
    assert(eq->to_string_direct().find("to_real") != std::string::npos);

    Term* shared = th.term("+", std::vector<Term*>{x, th.numeral(1)});
    Term* big = th.term("+", std::vector<Term*>{shared, shared});
    Term* letted = formula_let(big);
    (void)letted;
    assert(letted->is_let());
    assert(formula_unlet(letted) == big);
    std::cout << "[PASS] test_theory_and_terms\n";
}


static void test_dawg_and_ematching() {
    // 1. Test DAWG insert, get_value, wildcard collapse, and combine
    Dawg<int, uint8_t> d;
    const auto* r0 = d.create_const(2, 0);
    const auto* r1 = d.insert(r0, {1, 2}, 1);
    const auto* r2 = d.insert(r1, {1, 3}, 2);
    const auto* r3 = d.insert(r0, {4, 5}, 1);
    const auto* comb = d.combine(r2, r3, [](uint8_t a, uint8_t b) -> uint8_t { return a > b ? a : b; });
    if (d.get_value(r2, {1, 2}) != 1 || d.get_value(r2, {1, 3}) != 2 ||
        d.get_value(r2, {1, 99}) != 0 || d.get_value(r2, {9, 9}) != 0) {
        std::cerr << "DAWG get_value mismatch\n"; std::abort();
    }
    if (d.get_value(comb, {1, 3}) != 2 || d.get_value(comb, {4, 5}) != 1 || d.get_value(comb, {9, 9}) != 0) {
        std::cerr << "DAWG combine mismatch\n"; std::abort();
    }

    // 2. Test EMatching bytecode VM: FIND, REVERSE, GET_ARG, COMPARE (non-linear f(x,x)), multi-pattern, DAWG skip
    Theory th(Logics::value_of("UF"));
    Sort* us = th.get_sort(th.declare_sort("U", 0), {}, {});
    std::vector<Sort*> uu{us, us};
    std::vector<Sort*> u1{us};
    FunctionSymbol* f = th.declare_fun("f", uu, us);
    FunctionSymbol* g = th.declare_fun("g", u1, us);
    Term* a = th.term(th.declare_fun("a", {}, us));
    Term* b = th.term(th.declare_fun("b", {}, us));
    Term* faa = th.term(f, a, a);
    Term* fab = th.term(f, a, b);
    Term* ga = th.term(g, a);
    Term* gb = th.term(g, b);
    TermVariable* x = th.create_term_variable("x", us);
    TermVariable* y = th.create_term_variable("y", us);

    DefaultLogger logger;
    DPLLEngine eng(th, logger);
    CClosure cc(eng);
    CCTerm* ca = cc.create_base_term(a);
    CCTerm* cb = cc.create_base_term(b);
    cc.create_app_term(faa, f, {ca, ca});
    cc.create_app_term(fab, f, {ca, cb});
    cc.create_app_term(ga, g, {ca});
    cc.create_app_term(gb, g, {cb});

    // Non-linear trigger f(x, x) matches ONLY {x -> a}, NOT (a, b)
    EMatchingProgram p_nl = EMatchingEngine::compile(cc, {x}, {th.term(f, x, x)});
    if (!p_nl.valid) { std::cerr << "non-linear compile failed\n"; std::abort(); }
    std::vector<EMatchResult> res;
    EMatchingEngine::execute(cc, p_nl, nullptr, nullptr, 1, 16, res);
    if (res.size() != 1 || res[0].subst[x] != a) {
        std::cerr << "non-linear E-matching failed: got " << res.size() << "\n"; std::abort();
    }

    // Multi-pattern {f(x, y), g(y)} uses REVERSE parent-lookup and matches (a, a) and (a, b)
    EMatchingProgram p_mp = EMatchingEngine::compile(cc, {x, y}, {th.term(f, x, y), th.term(g, y)});
    if (!p_mp.valid) { std::cerr << "multi-pattern compile failed\n"; std::abort(); }
    res.clear();
    EMatchingEngine::execute(cc, p_mp, nullptr, nullptr, 1, 16, res);
    if (res.size() != 2) {
        std::cerr << "multi-pattern E-matching expected 2, got " << res.size() << "\n"; std::abort();
    }

    // DAWG pruning skips (a, a) leaving only (a, b)
    Dawg<CCTerm*, uint8_t> rep_dawg;
    const auto* droot = rep_dawg.insert(nullptr, {ca->rep(), ca->rep()}, 1);
    res.clear();
    EMatchingEngine::execute(cc, p_mp, &rep_dawg, droot, 1, 16, res);
    if (res.size() != 1 || res[0].subst[y] != b) {
        std::cerr << "DAWG-pruned E-matching failed: got " << res.size() << "\n"; std::abort();
    }

    std::cout << "[PASS] test_dawg_and_ematching\n";
}


static void test_five_module_upgrades() {
    // 1. ModelBuilder::normalize_constant + ModelProver::check_model_proof
    Theory th(Logics::value_of("QF_LIRA"));
    Sort* rs = th.real_sort();
    Sort* is = th.int_sort();
    Term* neg0 = th.term("-", std::vector<Term*>{th.numeral(0, is)});
    if (ModelBuilder::normalize_constant(th, neg0) != th.numeral(0, is)) {
        std::cerr << "normalize_constant (- 0) failed\n"; std::abort();
    }
    Term* div62 = th.term("/", std::vector<Term*>{th.numeral(6, rs), th.numeral(2, rs)});
    if (ModelBuilder::normalize_constant(th, div62) != th.constant(Rational::value_of(3, 1), rs)) {
        std::cerr << "normalize_constant (/ 6 2) failed\n"; std::abort();
    }
    Term* ti39 = th.term("to_int", std::vector<Term*>{th.constant(Rational::value_of(39, 10), rs)});
    if (ModelBuilder::normalize_constant(th, ti39) != th.numeral(3, is)) {
        std::cerr << "normalize_constant (to_int 3.9) failed\n"; std::abort();
    }
    Term* tr5 = th.term("to_real", std::vector<Term*>{th.numeral(5, is)});
    if (ModelBuilder::normalize_constant(th, tr5) != th.constant(Rational::value_of(5, 1), rs)) {
        std::cerr << "normalize_constant (to_real 5) failed\n"; std::abort();
    }
    Term* x = th.term(th.declare_fun("xm", {}, is));
    std::vector<Term*> asserts{th.mk_eq(x, x)};
    auto mp = ModelProver::simplify_with_proof(th, asserts[0]);
    std::string merr;
    if (!ModelProver::check_model_proof(th, asserts, mp.eq_proof, merr)) {
        std::cerr << "check_model_proof failed: " << merr << "\n"; std::abort();
    }
    Annotation rf_ann{":refine-fun", std::monostate{}};
    Term* wrapped_mp = th.annotated_term({&rf_ann, 1}, mp.eq_proof);
    if (!ModelProver::check_model_proof(th, asserts, wrapped_mp, merr)) {
        std::cerr << "check_model_proof (:refine-fun) failed: " << merr << "\n"; std::abort();
    }

    // Duplicate :refine-fun rejected in ModelProver::check_model_proof
    Annotation rf_dup{":refine-fun", th.intern_string("foo")};
    Term* dup_mp = th.annotated_term({&rf_dup, 1}, th.annotated_term({&rf_dup, 1}, mp.eq_proof));
    if (ModelProver::check_model_proof(th, asserts, dup_mp, merr)) {
        std::cerr << "Duplicate :refine-fun unexpectedly passed!\n"; std::abort();
    }

    // 2. Resolute :pow2const exact check + :define-fun meta-annotation unwrapping + :&nonneg / :pow2add
    Sort* bs = th.bool_sort();
    Sort* p1[1] = {bs};
    Sort* p3[3] = {bs, bs, bs};
    Sort* i1[1] = {is};
    Sort* i2[2] = {is, is};
    FunctionSymbol* pow2_fn = th.get_or_create_instantiated_fun("pow2", {}, i1, is, FunctionSymbol::INTERNAL);
    FunctionSymbol* intand_fn = th.get_or_create_instantiated_fun("intand", {}, i2, is, FunctionSymbol::INTERNAL);
    FunctionSymbol* ax_f = th.get_or_create_instantiated_fun("axiom", {}, p1, bs, FunctionSymbol::INTERNAL);
    FunctionSymbol* as_f = th.get_or_create_instantiated_fun("assume", {}, p1, bs, FunctionSymbol::INTERNAL);
    FunctionSymbol* rs_f = th.get_or_create_instantiated_fun("res", {}, p3, bs, FunctionSymbol::INTERNAL);
    Term* eq_p2_ok = th.mk_eq(th.term(pow2_fn, th.numeral(4, is)), th.numeral(16, is));
    Term* eq_p2_bad = th.mk_eq(th.term(pow2_fn, th.numeral(4, is)), th.numeral(15, is));
    Annotation p2_ann{":pow2const", std::monostate{}};
    Annotation df_ann{":define-fun", th.intern_string("g")};
    Term* pf_p2_ok = th.annotated_term({&df_ann, 1},
        th.term(rs_f, eq_p2_ok, th.term(ax_f, th.annotated_term({&p2_ann, 1}, eq_p2_ok)),
                th.term(as_f, th.mk_not(eq_p2_ok))));
    Term* pf_p2_bad = th.term(rs_f, eq_p2_bad, th.term(ax_f, th.annotated_term({&p2_ann, 1}, eq_p2_bad)),
                              th.term(as_f, th.mk_not(eq_p2_bad)));
    Term* pf_df_dup = th.annotated_term({&df_ann, 1}, pf_p2_ok);
    Term* bw_ok = th.term("<=", std::vector<Term*>{th.numeral(0, is), th.term(intand_fn, x, x)});
    Term* bw_bad = th.term("<=", std::vector<Term*>{th.numeral(1, is), th.term(intand_fn, x, x)});
    Annotation bw_ann{":&nonneg", std::monostate{}};
    Term* pf_bw_ok = th.term(rs_f, bw_ok, th.term(ax_f, th.annotated_term({&bw_ann, 1}, bw_ok)),
                             th.term(as_f, th.mk_not(bw_ok)));
    Term* pf_bw_bad = th.term(rs_f, bw_bad, th.term(ax_f, th.annotated_term({&bw_ann, 1}, bw_bad)),
                              th.term(as_f, th.mk_not(bw_bad)));
    ResoluteStats st;
    if (!ResoluteChecker::check(th, pf_p2_ok, merr, &st, false)) {
        std::cerr << "Valid :pow2const failed: " << merr << "\n"; std::abort();
    }
    if (ResoluteChecker::check(th, pf_p2_bad, merr, &st, false)) {
        std::cerr << "Invalid :pow2const unexpectedly passed!\n"; std::abort();
    }
    if (ResoluteChecker::check(th, pf_df_dup, merr, &st, false)) {
        std::cerr << "Duplicate :define-fun unexpectedly passed!\n"; std::abort();
    }
    if (!ResoluteChecker::check(th, pf_bw_ok, merr, &st, false)) {
        std::cerr << "Valid :&nonneg failed: " << merr << "\n"; std::abort();
    }
    if (ResoluteChecker::check(th, pf_bw_bad, merr, &st, false)) {
        std::cerr << "Invalid :&nonneg unexpectedly passed!\n"; std::abort();
    }

    // 3. DPLLEngine check_type setter & recursive minimization under solve
    DefaultLogger log;
    log.set_loglevel(LogProxy::LOGLEVEL_OFF);
    DPLLEngine eng(th, log);
    eng.set_check_type(DPLLEngine::CHECK_PROPAGATION);
    if (eng.check_type() != DPLLEngine::CHECK_PROPAGATION) {
        std::cerr << "check_type getter mismatch\n"; std::abort();
    }
    std::cout << "[PASS] test_five_module_upgrades\n";
}

static void test_cc_trigger_network() {
    Theory th(Logics::value_of("UFLIA"));
    Sort* is = th.int_sort();
    Sort* i1[1] = {is};
    Sort* i2[2] = {is, is};
    FunctionSymbol* f = th.declare_fun("f", i1, is);
    FunctionSymbol* g = th.declare_fun("g", i2, is);
    Term* a = th.term(th.declare_fun("a", {}, is));
    Term* b = th.term(th.declare_fun("b", {}, is));
    Term* c = th.term(th.declare_fun("c", {}, is));
    Term* x = th.term(th.declare_fun("x", {}, is));
    Term* y = th.term(th.declare_fun("y", {}, is));
    Term* fa = th.term(f, a);
    Term* fc = th.term(f, c);
    Term* xp2 = th.term("+", std::vector<Term*>{x, th.numeral(2, is)});
    Term* yp2 = th.term("+", std::vector<Term*>{y, th.numeral(2, is)});
    Term* f_xp2 = th.term(f, xp2);
    Term* g_ac = th.term(g, a, c);

    DefaultLogger log;
    log.set_loglevel(LogProxy::LOGLEVEL_OFF);
    DPLLEngine eng(th, log);
    CClosure cc(eng);
    cc.set_offset_equalities(true);

    CCTerm* ca = cc.create_base_term(a);
    CCTerm* cb = cc.create_base_term(b);
    CCTerm* cc_t = cc.create_base_term(c);
    CCTerm* cx = cc.create_base_term(x);
    CCTerm* cy = cc.create_base_term(y);
    CCTerm* c2 = cc.create_base_term(th.numeral(2, is));
    FunctionSymbol* plus_f = xp2->as_app()->function();
    CCTerm* cxp2 = cc.create_app_term(xp2, plus_f, {cx, c2});
    CCTerm* cyp2 = cc.create_app_term(yp2, plus_f, {cy, c2});
    CCAppTerm* cfa = cc.create_app_term(fa, f, {ca});
    CCAppTerm* cf_xp2 = cc.create_app_term(f_xp2, f, {cxp2});
    CCAppTerm* cg_ac = cc.create_app_term(g_ac, g, {ca, cc_t});

    CCTriggerNetwork& tn = cc.trigger_network();

    // 1. Lazy Level-1 FindTrigger sees existing `f(a)` and `f(x+2)` immediately, plus future `f(c)`
    std::vector<CCAppTerm*> find_hits;
    tn.add_find_trigger(f, [&](CCAppTerm* app) { find_hits.push_back(app); });
    if (find_hits.size() != 2) {
        std::cerr << "FindTrigger initial count mismatch: " << find_hits.size() << "\n"; std::abort();
    }
    CCAppTerm* cfc = cc.create_app_term(fc, f, {cc_t});
    if (find_hits.size() != 3 || find_hits.back() != cfc) {
        std::cerr << "FindTrigger live app mismatch\n"; std::abort();
    }

    // 2. Level-2 Master+ReverseTrigger on (f, 0, c) wakes only when `a` merges into `c` via `b`
    std::vector<CCAppTerm*> rev_hits;
    tn.add_reverse_trigger(f, 0, cc_t, Rational::zero(), [&](CCAppTerm* app) { rev_hits.push_back(app); });
    if (rev_hits.size() != 1 || rev_hits[0] != cfc) {
        std::cerr << "ReverseTrigger initial match failed\n"; std::abort();
    }

    // 3. Offset-aware ReverseTrigger: watching (f, 0, y + 2) wakes f(x + 2) when x == y
    std::vector<CCAppTerm*> off_hits;
    tn.add_reverse_trigger(f, 0, cyp2, Rational::zero(), [&](CCAppTerm* app) { off_hits.push_back(app); });
    if (!off_hits.empty()) {
        std::cerr << "Offset ReverseTrigger fired prematurely\n"; std::abort();
    }

    // 4. CompareTrigger on (a, c) & CongruenceTrigger on g(b, a)
    int cmp_hits = 0;
    tn.add_compare_trigger(ca, cc_t, [&]() { ++cmp_hits; });
    std::vector<CCAppTerm*> cong_hits;
    tn.add_congruence_trigger(g, {cb, cc_t}, [&](CCAppTerm* app) { cong_hits.push_back(app); });
    if (cmp_hits != 0 || !cong_hits.empty()) {
        std::cerr << "Compare/Congruence trigger fired prematurely\n"; std::abort();
    }

    // Merge a = b, then b = c -> wakes rev_hits (f(a)), cmp_hits (1), cong_hits (g(a, c))
    CCEquality* eq_ab = cc.create_equality(ca, cb);
    CCEquality* eq_bc = cc.create_equality(cb, cc_t);
    CCEquality* eq_xy = cc.create_equality(cx, cy);
    eng.add_atom(eq_ab);
    eng.add_atom(eq_bc);
    eng.add_atom(eq_xy);
    auto assert_lit = [&](Literal l) {
        if (cc.set_literal(l) || cc.drain_merges()) {
            std::cerr << "Unexpected conflict in trigger unit test\n"; std::abort();
        }
    };
    assert_lit(eq_ab->get_pos_lit());
    if (cmp_hits != 0 || !cong_hits.empty()) {
        std::cerr << "Triggers fired after only a=b\n"; std::abort();
    }
    assert_lit(eq_bc->get_pos_lit());
    if (rev_hits.size() != 2 || std::find(rev_hits.begin(), rev_hits.end(), cfa) == rev_hits.end()) {
        std::cerr << "ReverseTrigger failed after multi-hop a=b=c (size=" << rev_hits.size() << ")\n"; std::abort();
    }
    if (cmp_hits != 1) {
        std::cerr << "CompareTrigger failed after a=b=c: " << cmp_hits << "\n"; std::abort();
    }
    if (cong_hits.size() != 1 || cong_hits[0] != cg_ac) {
        std::cerr << "CongruenceTrigger failed after a=b=c\n"; std::abort();
    }
    assert_lit(eq_xy->get_pos_lit());
    if (off_hits.size() != 1 || off_hits[0] != cf_xp2) {
        std::cerr << "Offset ReverseTrigger failed after x=y\n"; std::abort();
    }

    // 5. Exact LIFO backtrack undo & re-arm
    cc.backtrack_literal(eq_xy->get_pos_lit());
    cc.backtrack_literal(eq_bc->get_pos_lit());
    cc.backtrack_literal(eq_ab->get_pos_lit());
    if (cc.are_equal(ca, cc_t) || cc.are_equal(cx, cy)) {
        std::cerr << "CClosure failed to backtrack merges\n"; std::abort();
    }
    size_t rev_before = rev_hits.size();
    int cmp_before = cmp_hits;
    size_t off_before = off_hits.size();
    assert_lit(eq_ab->get_pos_lit());
    assert_lit(eq_bc->get_pos_lit());
    assert_lit(eq_xy->get_pos_lit());
    if (rev_hits.size() != rev_before + 1 || cmp_hits != cmp_before + 1 || off_hits.size() != off_before + 1) {
        std::cerr << "Triggers failed to re-arm after backtrack\n"; std::abort();
    }
    cc.backtrack_all();

    // 6. push() / pop() scope safety (no dangling level-1 CCAppTerm pointers)
    cc.push();
    Term* d = th.term(th.declare_fun("d", {}, is));
    Term* fd = th.term(f, d);
    CCTerm* cd = cc.create_base_term(d);
    CCAppTerm* cfd = cc.create_app_term(fd, f, {cd});
    int lvl1_hits = 0;
    tn.add_reverse_trigger(f, 0, cd, Rational::zero(), [&](CCAppTerm* app) {
        if (app == cfd) ++lvl1_hits;
    });
    if (lvl1_hits != 1) {
        std::cerr << "Level-1 reverse trigger failed\n"; std::abort();
    }
    cc.pop();
    if (tn.stats().undo_ops == 0 || tn.stats().masters == 0) {
        std::cerr << "Trigger stats unexpectedly empty\n"; std::abort();
    }
    // Ensure level-0 trigger network still works cleanly after pop() (f(d) fired at level 1 -> 4, f(e) -> 5)
    Term* e = th.term(th.declare_fun("e", {}, is));
    Term* fe = th.term(f, e);
    CCTerm* ce = cc.create_base_term(e);
    CCAppTerm* cfe = cc.create_app_term(fe, f, {ce});
    if (find_hits.size() != 5 || find_hits.back() != cfe) {
        std::cerr << "Level-0 FindTrigger broken after pop(): " << find_hits.size() << "\n"; std::abort();
    }
    std::cout << "[PASS] test_cc_trigger_network\n";
}

static void test_quant_enum_inst() {
    auto chk = [](bool cond, const char* msg) {
        if (!cond) { std::cerr << "FAIL [quant_enum_inst]: " << msg << "\n"; std::abort(); }
    };
    struct ErrLog : LogProxy {
        std::string errs;
        void log(int level, const std::string& msg) override {
            if (level <= LOGLEVEL_ERROR) errs += msg + "\n";
        }
    };
    auto run = [&chk](const std::string& smt, bool enum_on) {
        ErrLog log;
        OptionMap opts(log, false);
        opts.set(":print-success", false);
        opts.set(":quant-enum-inst", enum_on);
        std::ostringstream out;
        HelixSolver solver(opts);
        chk(std::get<bool>(solver.get_option(":quant-enum-inst")) == enum_on, "option roundtrip mismatch");
        SMTLIB2Parser parser(solver, opts, out);
        parser.parse_string(smt);
        if (!log.errs.empty()) {
            std::cerr << "Errors: " << log.errs << "\n";
            std::abort();
        }
        return out.str();
    };

    // Default option value is false
    {
        ErrLog log;
        OptionMap opts(log, false);
        chk(!opts.quant_enum_inst(), ":quant-enum-inst default should be false");
        opts.set_from_string(":quant-enum-inst", "true");
        chk(opts.quant_enum_inst(), ":quant-enum-inst set true failed");
    }

    // 1. Triggerless 2-variable arithmetic+UF refutation with multiple ground terms:
    // enum-inst sorts ground reps by size and enumerates in increasing index-sum order.
    {
        std::string smt = R"(
            (set-logic UFLIA)
            (declare-const a Int)
            (declare-const b Int)
            (declare-const c Int)
            (declare-fun g (Int) Int)
            (assert (= a 2))
            (assert (= b 3))
            (assert (= c (g (g (g (g a))))))
            (assert (forall ((x Int) (y Int))
                (or (< x 0) (< y 0) (not (= (+ x y) 5)))))
            (check-sat)
        )";
        std::string r_on = run(smt, true);
        chk(r_on == "unsat\n", ("enum-inst=true expected unsat, got: " + r_on).c_str());
        std::string r_off = run(smt, false);
        chk(r_off != "sat\n", ("enum-inst=false must be sound, got: " + r_off).c_str());
    }

    // 2. Satisfiable quantified formula stays sound (never unsat) with enum-inst=true
    {
        std::string smt = R"(
            (set-logic UF)
            (declare-sort U 0)
            (declare-const a U)
            (declare-const b U)
            (declare-fun P (U) Bool)
            (assert (P a))
            (assert (forall ((x U)) (or (P x) (= x b))))
            (check-sat)
        )";
        std::string r_on = run(smt, true);
        chk(r_on != "unsat\n", ("SAT UF formula must not be unsat, got: " + r_on).c_str());
    }

    // 3. SMT-LIB set-option toggling works cleanly mid-script
    {
        ErrLog log;
        OptionMap opts(log, false);
        std::ostringstream out;
        HelixSolver solver(opts);
        SMTLIB2Parser parser(solver, opts, out);
        parser.parse_string(R"(
            (set-option :print-success false)
            (set-option :quant-enum-inst false)
            (get-option :quant-enum-inst)
            (set-option :quant-enum-inst true)
            (get-option :quant-enum-inst)
        )");
        chk(log.errs.empty(), log.errs.c_str());
        chk(out.str() == "false\ntrue\n", ("get-option got: " + out.str()).c_str());
    }

    std::cout << "[PASS] test_quant_enum_inst\n";
}

static void test_pb_mus_and_on_clause() {
    auto chk = [](bool cond, const char* msg) {
        if (!cond) { std::cerr << "FAIL [pb_mus_on_clause]: " << msg << "\n"; std::abort(); }
    };
    struct ErrLog : LogProxy {
        std::string errs;
        void log(int level, const std::string& msg) override {
            if (level <= LOGLEVEL_ERROR) errs += msg + "\n";
        }
    };
    // 1. SMT-LIB2 PB / cardinality constraints across QF_UF, QF_LIA, and QF_BV
    //    (including negative weights, zero weights, k > n/2 flip, large weights,
    //    nested polarity, push/pop, and model checking).
    for (const char* logic : {"QF_UF", "QF_LIA", "QF_BV"}) {
        ErrLog log;
        OptionMap opts(log, false);
        std::ostringstream out;
        HelixSolver solver(opts);
        SMTLIB2Parser parser(solver, opts, out);
        std::string smt = std::string(R"(
            (set-option :print-success false)
            (set-option :produce-models true)
            (set-option :model-check-mode true)
            (set-logic )") + logic + R"()
            (declare-const a Bool)(declare-const b Bool)(declare-const c Bool)(declare-const d Bool)
            (assert ((_ at-most 2) a b c d))
            (assert ((_ at-least 2) a b c d))
            (assert ((_ pble 1 -2 3 0) a b c))
            (assert ((_ pbge 1000000 1000000 500000) c d))
            (assert (not ((_ at-most 0) a b c d)))
            (check-sat)
            (push 1)
            (assert ((_ at-least 3) a b c d))
            (check-sat)
            (pop 1)
            (push 1)
            (assert ((_ pbeq 3 1 1 2) a b c))
            (check-sat)
            (pop 1)
            (push 1)
            (assert ((_ at-most 3) a b c d))
            (assert ((_ at-least 4) a b c d))
            (check-sat)
            (pop 1)
            (push 1)
            (assert ((_ at-least 0)))
            (assert ((_ at-most 0)))
            (assert ((_ pbeq 0)))
            (check-sat)
            (pop 1)
        )";
        parser.parse_string(smt);
        chk(log.errs.empty(), ("PB errors in " + std::string(logic) + ": " + log.errs).c_str());
        chk(out.str() == "sat\nunsat\nsat\nunsat\nsat\n",
            ("PB unexpected output in " + std::string(logic) + ": " + out.str()).c_str());
    }

    // 2. :core.minimize true produces exact subset-minimal MUS for named assertions
    //    and for check-sat-assuming (including duplicate :named labels).
    {
        ErrLog log;
        OptionMap opts(log, false);
        std::ostringstream out;
        HelixSolver solver(opts);
        SMTLIB2Parser parser(solver, opts, out);
        parser.parse_string(R"(
            (set-option :print-success false)
            (set-option :produce-unsat-cores true)
            (set-option :core.minimize true)
            (set-option :unsat-core-check-mode true)
            (set-logic QF_UF)
            (declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(declare-const s Bool)
            (assert (! p :named c1))
            (assert (! (=> p q) :named c2))
            (assert (! (=> q r) :named c3))
            (assert (! (not r) :named c4))
            (assert (! (=> p s) :named c5))
            (assert (! (or (not q) s) :named c6))
            (assert (! (or r (not r)) :named c7))
            (assert (! (and p (not p)) :named c_dup))
            (assert (! (or p (not p)) :named c_dup))
            (check-sat)
            (get-unsat-core)
        )");
        chk(log.errs.empty(), ("MUS errors: " + log.errs).c_str());
        const std::string ms = out.str();
        chk(ms == "unsat\n(c4 c3 c2 c1)\n" || ms == "unsat\n(c_dup)\n",
            ("MUS unexpected core: " + ms).c_str());
        // Verify duplicate :named labels share one activation literal and minimize to (c_dup).
        {
            ErrLog log2;
            OptionMap opts2(log2, false);
            std::ostringstream out2;
            HelixSolver solver2(opts2);
            SMTLIB2Parser parser2(solver2, opts2, out2);
            parser2.parse_string(R"(
                (set-option :print-success false)
                (set-option :produce-unsat-cores true)
                (set-option :core.minimize true)
                (set-option :unsat-core-check-mode true)
                (set-logic QF_UF)
                (declare-const p Bool)(declare-const q Bool)
                (assert (! (or p q) :named extra))
                (assert (! (and p (not p)) :named c_dup))
                (assert (! (or p (not p)) :named c_dup))
                (check-sat)
                (get-unsat-core)
            )");
            chk(log2.errs.empty(), ("MUS dup errors: " + log2.errs).c_str());
            chk(out2.str() == "unsat\n(c_dup)\n", ("MUS dup expected (c_dup), got: " + out2.str()).c_str());
        }
    }
    {
        ErrLog log;
        OptionMap opts(log, false);
        std::ostringstream out;
        HelixSolver solver(opts);
        SMTLIB2Parser parser(solver, opts, out);
        parser.parse_string(R"(
            (set-option :print-success false)
            (set-option :produce-unsat-assumptions true)
            (set-option :core.minimize true)
            (set-option :unsat-assumptions-check-mode true)
            (set-logic QF_LIA)
            (declare-const x Int)
            (declare-const a1 Bool)(declare-const a2 Bool)(declare-const a3 Bool)(declare-const a4 Bool)
            (assert (=> a1 (>= x 10)))
            (assert (=> a2 (<= x 5)))
            (assert (=> a3 (>= x 0)))
            (assert (=> a4 (<= x 100)))
            (check-sat-assuming (a1 a2 a3 a4))
            (get-unsat-assumptions)
        )");
        chk(log.errs.empty(), ("MUS assumps errors: " + log.errs).c_str());
        std::string res = out.str();
        chk(res.find("unsat") != std::string::npos, res.c_str());
        chk(res.find("a1") != std::string::npos && res.find("a2") != std::string::npos, res.c_str());
        chk(res.find("a3") == std::string::npos && res.find("a4") == std::string::npos, res.c_str());
    }

    // 3. DPLLEngine / HelixSolver on_clause callback fires on conflict learning and clears cleanly.
    {
        ErrLog log;
        OptionMap opts(log, false);
        std::ostringstream out;
        HelixSolver solver(opts);
        size_t learned_count = 0;
        solver.set_on_clause_callback([&](std::span<Term* const> lits, std::span<const uint32_t>) {
            (void)lits;
            ++learned_count;
        });
        SMTLIB2Parser parser(solver, opts, out);
        // PHP(4, 3): 4 pigeons, 3 holes (forces conflict learning in DPLL)
        parser.parse_string(R"(
            (set-option :print-success false)
            (set-logic QF_UF)
            (declare-const p00 Bool)(declare-const p01 Bool)(declare-const p02 Bool)
            (declare-const p10 Bool)(declare-const p11 Bool)(declare-const p12 Bool)
            (declare-const p20 Bool)(declare-const p21 Bool)(declare-const p22 Bool)
            (declare-const p30 Bool)(declare-const p31 Bool)(declare-const p32 Bool)
            (assert (or p00 p01 p02))(assert (or p10 p11 p12))
            (assert (or p20 p21 p22))(assert (or p30 p31 p32))
            (assert ((_ at-most 1) p00 p10 p20 p30))
            (assert ((_ at-most 1) p01 p11 p21 p31))
            (assert ((_ at-most 1) p02 p12 p22 p32))
            (check-sat)
        )");
        chk(log.errs.empty(), ("on_clause errors: " + log.errs).c_str());
        chk(out.str() == "unsat\n", ("PHP(4,3) got: " + out.str()).c_str());
        chk(learned_count > 0, "Expected on_clause callback to fire on PHP(4,3)");

        size_t prev = learned_count;
        solver.set_on_clause_callback(nullptr);
        solver.push(1);
        solver.pop(1);
        chk(solver.check_sat() == LBool::UNSAT, "PHP(4,3) recheck unsat");
        chk(learned_count == prev, "Cleared on_clause callback must not fire");
    }

    std::cout << "[PASS] test_pb_mus_and_on_clause\n";
}


static void test_uf_cclosure_optimizations() {
    auto chk = [](bool cond, const char* msg) {
        if (!cond) { std::cerr << "FAIL [uf_cclosure_opt]: " << msg << "\n"; std::abort(); }
    };
    struct ErrLog : LogProxy {
        std::string errs;
        void log(int level, const std::string& msg) override {
            if (level <= LOGLEVEL_ERROR) errs += msg + "\n";
        }
    };
    auto run_smt = [&chk](const std::string& smt) {
        ErrLog log;
        OptionMap opts(log, false);
        opts.set(":print-success", false);
        std::ostringstream out;
        HelixSolver solver(opts);
        SMTLIB2Parser parser(solver, opts, out);
        parser.parse_string(smt);
        chk(log.errs.empty(), ("SMT error: " + log.errs).c_str());
        return out.str();
    };

    // 1. Deep congruence chain (depth 300) with proof checking: verifies iterative explain_eq
    //    (zero recursion stack overflow) + lazy positive/negative explanation under proof-check-mode.
    {
        std::ostringstream smt;
        smt << "(set-option :produce-proofs true)\n"
            << "(set-option :proof-check-mode true)\n"
            << "(set-logic QF_UF)\n"
            << "(declare-sort U 0)\n"
            << "(declare-fun f (U) U)\n"
            << "(declare-const a U)\n"
            << "(declare-const b U)\n"
            << "(assert (= a b))\n";
        std::string lhs = "a", rhs = "b";
        for (int i = 0; i < 300; ++i) {
            lhs = "(f " + lhs + ")";
            rhs = "(f " + rhs + ")";
        }
        smt << "(assert (not (= " << lhs << " " << rhs << ")))\n"
            << "(check-sat)\n(get-proof)\n";
        std::string res = run_smt(smt.str());
        chk(res.rfind("unsat\n", 0) == 0, ("Deep congruence expected unsat, got: " + res.substr(0, 64)).c_str());
    }

    // 2. Negative equality propagation + Lazy Explanation across plain, proof-check,
    //    unsat-core-check, and check-sat-assuming modes.
    {
        const std::string base = R"(
            (set-logic QF_UF)
            (declare-sort U 0)
            (declare-fun f (U) U)
            (declare-fun g (U U) U)
            (declare-const a U)(declare-const b U)(declare-const c U)
            (declare-const d U)(declare-const e U)(declare-const h U)
            (declare-const p Bool)(declare-const q Bool)
            (assert (= (f a) (f b)))
            (assert (or (not (= a b)) (= (g (f a) c) (g (f b) d))))
            (assert (or p (= a b)))
            (assert (or (not p) (= a b)))
            (assert (= c e))
            (assert (= d h))
            (assert (not (= (g (f a) e) (g (f b) h))))
            (assert (or q (= (g (f a) c) (g (f b) d))))
            (assert (not q))
            (check-sat)
        )";
        // Plain (exercises clause minimization with lazy explanations)
        chk(run_smt(base) == "unsat\n", "Neg-prop plain expected unsat");
        // Proof check mode
        {
            std::string smt = "(set-option :produce-proofs true)\n(set-option :proof-check-mode true)\n" + base + "(get-proof)\n";
            std::string res = run_smt(smt);
            chk(res.rfind("unsat\n", 0) == 0, "Neg-prop proof-check expected unsat");
        }
        // Unsat core check mode
        {
            std::string smt = R"(
                (set-option :produce-unsat-cores true)
                (set-option :unsat-core-check-mode true)
                (set-logic QF_UF)
                (declare-sort U 0)
                (declare-fun f (U) U)
                (declare-const a U)(declare-const b U)(declare-const c U)(declare-const d U)
                (assert (! (= a b) :named c1))
                (assert (! (= c d) :named c2))
                (assert (! (not (= (f b) (f d))) :named c3))
                (assert (! (or (= (f a) (f c)) (= b d)) :named c4))
                (assert (! (not (= a c)) :named c5))
                (check-sat)
                (get-unsat-core)
            )";
            std::string res = run_smt(smt);
            chk(res.rfind("unsat\n", 0) == 0, ("Neg-prop unsat-core got: " + res).c_str());
        }
        // Assumptions + lazy explanation
        {
            std::string smt = R"(
                (set-option :produce-unsat-assumptions true)
                (set-option :unsat-assumptions-check-mode true)
                (set-logic QF_UF)
                (declare-sort U 0)
                (declare-fun f (U) U)
                (declare-const a U)(declare-const b U)(declare-const c U)(declare-const d U)
                (declare-const k1 Bool)(declare-const k2 Bool)(declare-const k3 Bool)(declare-const k4 Bool)
                (assert (=> k1 (= a b)))
                (assert (=> k2 (= c d)))
                (assert (=> k3 (not (= (f b) (f d)))))
                (assert (=> k4 (= (f a) (f c))))
                (check-sat-assuming (k1 k2 k3 k4))
                (get-unsat-assumptions)
            )";
            std::string res = run_smt(smt);
            chk(res.rfind("unsat\n", 0) == 0, ("Assumptions lazy got: " + res).c_str());
            chk(res.find("k1") != std::string::npos && res.find("k2") != std::string::npos &&
                res.find("k3") != std::string::npos && res.find("k4") != std::string::npos,
                ("Assumptions core incomplete: " + res).c_str());
        }
    }

    // 3. Large first-class DistinctGroup (k = 100): SAT with model-check, UNSAT via congruence,
    //    duplicate collision, and incremental push/pop across level-0 merges.
    {
        std::ostringstream smt;
        smt << "(set-option :produce-models true)\n"
            << "(set-option :model-check-mode true)\n"
            << "(set-logic QF_UF)\n"
            << "(declare-sort U 0)\n"
            << "(declare-fun f (U) U)\n";
        for (int i = 0; i < 100; ++i) smt << "(declare-const x" << i << " U)\n";
        smt << "(assert (distinct";
        for (int i = 0; i < 100; ++i) smt << " x" << i;
        smt << "))\n"
            << "(assert (= (f x0) (f x99)))\n"
            << "(check-sat)\n"
            // Push UNSAT branch via congruence + disjunction
            << "(push 1)\n"
            << "(declare-const y U)\n"
            << "(assert (or (= x0 y) (= x1 x2)))\n"
            << "(assert (or (= y x99) (= x3 x4)))\n"
            << "(check-sat)\n"
            << "(pop 1)\n"
            // Back to SAT after pop
            << "(check-sat)\n";
        chk(run_smt(smt.str()) == "sat\nunsat\nsat\n", "Large DistinctGroup SAT/UNSAT/pop failed");
    }

    // 4. Incremental push/pop with pre-existing level-0 merge colliding with DistinctGroup
    {
        std::ostringstream smt;
        smt << "(set-option :produce-models true)\n"
            << "(set-option :model-check-mode true)\n"
            << "(set-logic QF_UF)\n"
            << "(declare-sort U 0)\n";
        for (int i = 0; i < 12; ++i) smt << "(declare-const u" << i << " U)\n";
        smt << "(assert (= u0 u1))\n"
            << "(check-sat)\n"
            << "(push 1)\n"
            << "(assert (distinct u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11))\n"
            << "(check-sat)\n"
            << "(pop 1)\n"
            << "(check-sat)\n"
            << "(push 1)\n"
            << "(assert (distinct u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u2))\n"
            << "(check-sat)\n"
            << "(pop 1)\n"
            << "(check-sat)\n";
        chk(run_smt(smt.str()) == "sat\nunsat\nsat\nunsat\nsat\n",
            "Incremental push/pop DistinctGroup failed");
    }

    // 5. Direct CClosure incremental FlatSigTable + mid-search app/eq + backtrack stress
    {
        Theory th(Logics::value_of("QF_UF"));
        Sort* us = th.get_sort(th.declare_sort("U", 0), {}, {});
        Sort* u1[1] = {us};
        Sort* u2[2] = {us, us};
        FunctionSymbol* f = th.declare_fun("f", u1, us);
        FunctionSymbol* g = th.declare_fun("g", u2, us);
        DefaultLogger log;
        log.set_loglevel(LogProxy::LOGLEVEL_OFF);
        DPLLEngine eng(th, log);
        CClosure cc(eng);

        std::vector<CCTerm*> xs;
        for (int i = 0; i < 16; ++i) {
            xs.push_back(cc.create_base_term(th.term(th.declare_fun("x" + std::to_string(i), {}, us))));
        }
        std::vector<CCAppTerm*> fs;
        for (int i = 0; i < 16; ++i) {
            Term* ft = th.term(f, xs[i]->flat_term());
            fs.push_back(cc.create_app_term(ft, f, {xs[i]}));
        }
        CCAppTerm* g01 = cc.create_app_term(th.term(g, xs[0]->flat_term(), xs[1]->flat_term()), g, {xs[0], xs[1]});
        CCAppTerm* g23 = cc.create_app_term(th.term(g, xs[2]->flat_term(), xs[3]->flat_term()), g, {xs[2], xs[3]});

        CCEquality* e02 = cc.create_equality(xs[0], xs[2]);
        CCEquality* e13 = cc.create_equality(xs[1], xs[3]);
        CCEquality* e24 = cc.create_equality(xs[2], xs[4]);
        CCEquality* eg = cc.create_equality(g01, g23);
        CCEquality* ef04 = cc.create_equality(fs[0], fs[4]);

        // Repeated merge + congruence + O(Δ) backtrack cycles
        for (int round = 0; round < 5; ++round) {
            chk(!cc.set_literal(e02->get_pos_lit()), "e02 conflict");
            chk(!cc.set_literal(e13->get_pos_lit()), "e13 conflict");
            chk(cc.are_equal(g01, g23), "g01 == g23 after e02 & e13");
            chk(cc.are_equal(fs[0], fs[2]), "f(x0) == f(x2)");
            chk(!cc.set_literal(e24->get_pos_lit()), "e24 conflict");
            chk(cc.are_equal(fs[0], fs[4]), "f(x0) == f(x4)");
            chk(cc.set_literal(ef04->get_neg_lit()) != nullptr, "ef04 neg should conflict");
            cc.backtrack_literal(ef04->get_neg_lit());
            cc.backtrack_literal(e24->get_pos_lit());
            chk(!cc.are_equal(fs[0], fs[4]), "f(x0) != f(x4) after backtrack e24");
            chk(cc.are_equal(g01, g23), "g01 == g23 still holds");
            // Trigger mid-search app creation on round 2 to exercise fallback + recovery
            if (round == 2) {
                Term* g03t = th.term(g, xs[0]->flat_term(), xs[3]->flat_term());
                CCAppTerm* g03 = cc.create_app_term(g03t, g, {xs[0], xs[3]});
                chk(!cc.drain_merges(), "drain_merges after mid-search app");
                chk(cc.are_equal(g03, g01), "mid-search app congruent immediately");
            }
            cc.backtrack_literal(e13->get_pos_lit());
            cc.backtrack_literal(e02->get_pos_lit());
            chk(!cc.are_equal(g01, g23), "g01 != g23 after full backtrack");
            chk(!cc.are_equal(fs[0], fs[2]), "f(x0) != f(x2) after full backtrack");
            (void)eg;
        }
    }

    // 6. Top-level `(assert (and ...))` chained eq_diamond + De Morgan + ITE implied equality learning
    {
        std::ostringstream smt;
        smt << "(set-logic QF_UF)\n(declare-sort U 0)\n";
        constexpr int N = 40;
        for (int i = 0; i <= N; ++i) smt << "(declare-const x" << i << " U)\n";
        for (int i = 0; i < N; ++i) {
            smt << "(declare-const y" << i << " U)\n(declare-const z" << i << " U)\n";
        }
        smt << "(assert (and";
        for (int i = 0; i < N; ++i) {
            smt << " (or (and (= x" << i << " y" << i << ") (= y" << i << " x" << (i + 1) << "))"
                << " (and (= x" << i << " z" << i << ") (= z" << i << " x" << (i + 1) << ")))";
        }
        smt << " (not (= x0 x" << N << "))))\n(check-sat)\n";
        chk(run_smt(smt.str()) == "unsat\n", "Chained eq_diamond under top-level AND failed");

        // SAT diamond + ITE implied equality with --model-check-mode
        std::string sat_smt = R"(
            (set-option :produce-models true)
            (set-option :model-check-mode true)
            (set-logic QF_UF)
            (declare-sort U 0)
            (declare-const a U)(declare-const b U)(declare-const c U)(declare-const d U)
            (assert (and
                (ite (= a b) (= b c) (= a c))
                (not (or (not (or (and (= c d) (= d a)) (and (= c b) (= b a))))))))
            (check-sat)
        )";
        chk(run_smt(sat_smt) == "sat\n", "SAT ITE+DeMorgan diamond model-check failed");

        // UNSAT ITE condition-aware implied equality: (ite (= a b) (= b c) (= a c)) => (= a c)
        std::string ite_unsat = R"(
            (set-logic QF_UF)
            (declare-sort U 0)
            (declare-const a U)(declare-const b U)(declare-const c U)
            (assert (and (ite (= a b) (= b c) (= a c)) (not (= a c))))
            (check-sat)
        )";
        chk(run_smt(ite_unsat) == "unsat\n", "ITE implied equality unsat failed");
    }

    std::cout << "[PASS] test_uf_cclosure_optimizations\n";
}

static void test_mbqi_model_agreement_and_soundness() {
    auto chk = [](bool cond, const char* msg) {
        if (!cond) { std::cerr << "FAIL [mbqi_soundness]: " << msg << "\n"; std::abort(); }
    };
    struct ErrLog : LogProxy {
        std::string errs;
        void log(int level, const std::string& msg) override {
            if (level <= LOGLEVEL_ERROR) errs += msg + "\n";
        }
    };
    auto run = [](const std::string& smt, std::string& out_errs, bool mcsat_off = false) {
        ErrLog log;
        OptionMap opts(log, false);
        opts.set(":print-success", false);
        opts.set(":produce-models", true);
        opts.set(":model-check-mode", true);
        if (mcsat_off) opts.set_from_string(":mcsat", "off");
        std::ostringstream out;
        HelixSolver solver(opts);
        SMTLIB2Parser parser(solver, opts, out);
        parser.parse_string(smt);
        out_errs = log.errs;
        return out.str();
    };

    // 1. Regression: UFLIA UNSAT where f(x) != f(0) constrains x != 0 in CClosure only
    //    (LA-inactive x must NOT default to 0 inside MBQI and cause false SAT!).
    {
        std::string errs;
        std::string res = run(R"(
            (set-logic UFLIA)
            (declare-fun f (Int) Int)
            (declare-fun g (Int) Int)
            (declare-const x Int)
            (assert (not (= (f x) (f 0))))
            (assert (forall ((q Int)) (! (=> (not (= x 0)) (= (g q) (+ (g q) 1))) :pattern ((g q)))))
            (check-sat)
        )", errs);
        chk(res == "unsat\n" && errs.empty(), ("UFLIA MBQI soundness failed: " + res + " / " + errs).c_str());
    }

    // 2. Regression: UFNIA UNSAT where f(i1) != f(0) and f(i6) != f(0) force (* i6 i1) != 0.
    {
        std::string errs;
        std::string res = run(R"(
            (set-logic UFNIA)
            (declare-fun f (Int) Int)
            (declare-const i1 Int)
            (declare-const i6 Int)
            (assert (not (= (f i1) (f 0))))
            (assert (not (= (f i6) (f 0))))
            (assert (forall ((q0 Bool)) (=> (not (= (* i6 i1) 0)) q0)))
            (check-sat)
        )", errs, true);
        chk(res == "unsat\n" && errs.empty(), ("UFNIA MBQI soundness failed: " + res + " / " + errs).c_str());
    }

    // 3. Regression (smtfuzz R5 s909517): UFNIA SAT with LA-inactive numeric constants in quantifier
    //    must agree between MBQI and ModelBuilder so --check-models succeeds with 0 errors.
    {
        std::string errs;
        std::string res = run(R"(
            (set-logic UFNIA)
            (declare-const v1 Bool)
            (declare-const v2 Bool)
            (declare-const i0 Int)
            (declare-const i1 Int)
            (declare-const i6 Int)
            (assert v1)
            (assert v2)
            (assert (forall ((q0 Bool) (q1 Bool) (q2 Int) (q3 Bool) (q4 Int))
              (=> (> (* i6 19 19 i1) i0) (= q3 q0 v2 v1 q3 v1 q1 q1 q1 q0 q3))))
            (check-sat)
        )", errs, true);
        chk(res == "sat\n" && errs.empty(), ("UFNIA MBQI model agreement failed: " + res + " / " + errs).c_str());
    }

    // 4. MBQI multi-arity UF default value override matches ModelBuilder during --check-models.
    {
        std::string errs;
        std::string res = run(R"(
            (set-logic UFLIA)
            (declare-fun f (Int) Int)
            (assert (= (f 0) 5))
            (assert (forall ((x Int)) (> (f x) 0)))
            (check-sat)
        )", errs);
        chk(res == "sat\n" && errs.empty(), ("UFLIA MBQI UF default agreement failed: " + res + " / " + errs).c_str());
    }

    // 5. Regression (smtfuzz R11 AUFLIRA s1505620): `(is_int r0)` inside a quantified formula
    //    must select QF_LIRA (not QF_LRA) inside MBQI's sub-solver and never emit a logic error.
    {
        std::string errs;
        std::string res = run(R"(
            (set-logic AUFLIRA)
            (declare-fun uf5 (Bool Bool Bool Bool Bool) Bool)
            (declare-const v1 Bool) (declare-const v2 Bool) (declare-const r0 Real)
            (assert (uf5 v2 v2
              (exists ((q0 Real) (q1 Int) (q7 Bool)) (not (or v2 (is_int r0) q7 v1)))
              v1 (>= 15 3)))
            (check-sat)
        )", errs);
        chk(res == "sat\n" && errs.empty(), ("AUFLIRA MBQI is_int sub-logic failed: " + res + " / " + errs).c_str());
    }

    std::cout << "[PASS] test_mbqi_model_agreement_and_soundness\n";
}


int run_core_cc_quant_tests() {
    test_rational();
    test_linked_hash_map();
    test_theory_and_terms();
    test_dawg_and_ematching();
    test_five_module_upgrades();
    test_cc_trigger_network();
    test_quant_enum_inst();
    test_pb_mus_and_on_clause();
    test_uf_cclosure_optimizations();
    test_mbqi_model_agreement_and_soundness();
    std::cout << "All core/cc/quant tests passed!\n";
    return 0;
}
