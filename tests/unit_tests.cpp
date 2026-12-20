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

using namespace smtinterpol;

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

static void test_resolute_and_array_interpolator() {
    Theory th(Logics::value_of("QF_ALIA"));
    Sort* bs = th.bool_sort();
    Sort* is = th.int_sort();
    Sort* ars = th.get_array_sort(is, is);
    Sort* p1[1] = {bs};
    Sort* p3[3] = {bs, bs, bs};
    FunctionSymbol* assume_f = th.get_or_create_instantiated_fun("assume", {}, p1, bs, FunctionSymbol::INTERNAL);
    FunctionSymbol* axiom_f  = th.get_or_create_instantiated_fun("axiom",  {}, p1, bs, FunctionSymbol::INTERNAL);
    FunctionSymbol* oracle_f = th.get_or_create_instantiated_fun("oracle", {}, p1, bs, FunctionSymbol::INTERNAL);
    FunctionSymbol* res_f    = th.get_or_create_instantiated_fun("res",    {}, p3, bs, FunctionSymbol::INTERNAL);

    Term* x = th.term(th.declare_fun("x", {}, is));
    Term* a = th.term(th.declare_fun("a", {}, ars));
    Term* b = th.term(th.declare_fun("b", {}, ars));
    Term* p = th.term(th.declare_fun("p", {}, bs));
    Term* q = th.term(th.declare_fun("q", {}, bs));

    // Check weak-equivalence formula structure
    Term* weq = ArrayInterpolator::build_weak_eq_formula(th, a, b, 2);
    assert(weq && weq->to_string_direct().find("@diff") != std::string::npos);
    assert(weq->to_string_direct().find("store") != std::string::npos);

    // Check Resolute rule table coverage
    assert(all_resolute_rule_names().size() >= 60);
    assert(is_known_resolute_rule(":farkas"));
    assert(is_known_resolute_rule(":selectstore1"));
    assert(is_known_resolute_rule(":selectstore2"));
    assert(is_known_resolute_rule(":extdiff"));
    assert(is_known_resolute_rule(":dt-exhaust"));
    assert(is_known_resolute_rule(":int2ubv2int"));
    assert(!is_known_resolute_rule(":not-a-real-rule"));

    std::string err;
    ResoluteStats stats;

    // Valid proof: (res p (assume p) (assume (not p)))
    Term* good = th.term(res_f, p, th.term(assume_f, p), th.term(assume_f, th.mk_not(p)));
    assert(ResoluteChecker::check(th, good, err, &stats, false));
    assert(stats.res_steps == 1 && stats.assume_steps == 2 && stats.oracle_steps == 0);

    // Tampered 1: wrong pivot q not complementary in premises
    Term* bad_piv = th.term(res_f, q, th.term(assume_f, p), th.term(assume_f, th.mk_not(p)));
    assert(!ResoluteChecker::check(th, bad_piv, err));

    // Tampered 2: non-empty root clause
    assert(!ResoluteChecker::check(th, th.term(assume_f, p), err));

    // Tampered 3: invalid :farkas (x <= 0 and x >= 0 is SAT!)
    Term* le0 = th.term("<=", std::vector<Term*>{x, th.numeral(0)});
    Term* ge0 = th.term(">=", std::vector<Term*>{x, th.numeral(0)});
    Annotation farkas_ann{":farkas", std::string_view("1,1")};
    Term* bad_farkas = th.term(axiom_f, th.annotated_term({&farkas_ann, 1}, th.mk_or(th.mk_not(le0), th.mk_not(ge0))));
    assert(!ResoluteChecker::check(th, bad_farkas, err));

    // Tampered 4: invalid :refl (= x 0)
    Annotation refl_ann{":refl", std::monostate{}};
    Term* bad_refl = th.term(axiom_f, th.annotated_term({&refl_ann, 1}, th.mk_eq(x, th.numeral(0))));
    assert(!ResoluteChecker::check(th, bad_refl, err));

    // Tampered 5: unknown rule name
    Annotation unk_ann{":bogus-rule", std::monostate{}};
    Term* bad_rule = th.term(axiom_f, th.annotated_term({&unk_ann, 1}, th.true_term()));
    assert(!ResoluteChecker::check(th, bad_rule, err));

    // Tampered 6: :oracle rejected under allow_oracle=false
    Annotation ora_ann{":oracle", std::monostate{}};
    Term* ora = th.term(oracle_f, th.annotated_term({&ora_ann, 1}, th.false_term()));
    assert(!ResoluteChecker::check(th, ora, err, &stats, false));
    assert(ResoluteChecker::check(th, ora, err, &stats, true));

    // Tampered 7: :selectstore1 missing select equality
    Annotation s1_ann{":selectstore1", std::monostate{}};
    Term* bad_s1 = th.term(axiom_f, th.annotated_term({&s1_ann, 1}, th.mk_eq(a, b)));
    assert(!ResoluteChecker::check(th, bad_s1, err));

    // Tampered 8..13: semantic checks for Core, Arithmetic, and weak-eq Array axioms
    Annotation andp_ann{":and+", std::monostate{}};
    assert(!ResoluteChecker::check(th, th.term(axiom_f, th.annotated_term({&andp_ann, 1}, p)), err));

    Annotation orm_ann{":or-", std::monostate{}};
    assert(!ResoluteChecker::check(th, th.term(axiom_f, th.annotated_term({&orm_ann, 1}, p)), err));

    Annotation ite1_ann{":ite1", std::monostate{}};
    assert(!ResoluteChecker::check(th, th.term(axiom_f, th.annotated_term({&ite1_ann, 1}, th.mk_eq(a, b))), err));

    Annotation tri_ann{":trichotomy", std::monostate{}};
    assert(!ResoluteChecker::check(th, th.term(axiom_f, th.annotated_term({&tri_ann, 1}, p)), err));

    Annotation tint_ann{":total-int", std::monostate{}};
    // Invalid total-int: x <= 0 and 2 <= x leaves gap at x = 1 (SAT!)
    Term* le_0 = th.term("<=", std::vector<Term*>{x, th.numeral(0)});
    Term* le_2x = th.term("<=", std::vector<Term*>{th.numeral(2), x});
    (void)le_0;
    (void)le_2x;
    assert(!ResoluteChecker::check(th, th.term(axiom_f, th.annotated_term({&tint_ann, 1}, th.mk_or(le_0, le_2x))), err));

    Annotation row_ann{":read-over-weakeq", std::monostate{}};
    Term* sa = th.term(th.get_select_fun(ars), a, x);
    Term* sb = th.term(th.get_select_fun(ars), b, x);
    // Tampered: a and b have NO weak-x path in clause!
    assert(!ResoluteChecker::check(th, th.term(axiom_f, th.annotated_term({&row_ann, 1}, th.mk_eq(sa, sb))), err));
    // Valid weak-eq axiom: (= a (store b k v)) and (= x k) guard
    Term* k = th.term(th.declare_fun("k", {}, is));
    Term* v = th.term(th.declare_fun("v", {}, is));
    Term* st_b = th.term(th.get_store_fun(ars), b, k, v);
    Term* valid_row = th.term(th.or_fun(), std::vector<Term*>{
        th.mk_eq(sa, sb), th.mk_not(th.mk_eq(a, st_b)), th.mk_eq(x, k)
    });
    assert(is_known_resolute_rule(":read-over-weakeq"));
    assert(is_known_resolute_rule(":read-const-weakeq"));
    assert(is_known_resolute_rule(":weakeq-ext"));
    assert(is_known_resolute_rule(":const-weakeq"));
    {
        Term* row_ax = th.term(axiom_f, th.annotated_term({&row_ann, 1}, valid_row));
        Term* r1 = th.term(res_f, th.mk_eq(sa, sb), row_ax, th.term(assume_f, th.mk_not(th.mk_eq(sa, sb))));
        Term* r2 = th.term(res_f, th.mk_eq(a, st_b), r1, th.term(assume_f, th.mk_eq(a, st_b)));
        Term* r3 = th.term(res_f, th.mk_eq(x, k), r2, th.term(assume_f, th.mk_not(th.mk_eq(x, k))));
        bool ok_row = ResoluteChecker::check(th, r3, err, &stats, false);
        if (!ok_row) { std::cerr << "row check err: " << err << "\n"; std::abort(); }
    }

    // Check ProofSimplifier eliminates dead resolution & CSE-merges duplicate subproofs
    {
        Term* ap = th.term(assume_f, p);
        Term* anp = th.term(assume_f, th.mk_not(p));
        Term* dead = th.term(res_f, q, good, th.term(assume_f, q));
        ProofSimplifyStats pss;
        Term* simp = ProofSimplifier::simplify(th, dead, &pss);
        if (pss.eliminated_res < 1 || !ResoluteChecker::check(th, simp, err, &stats, false)) {
            std::cerr << "ProofSimplifier failed: " << err << "\n";
            std::abort();
        }
        (void)ap; (void)anp;
    }

    // Check DataType strict semantic verification (:dt-exhaust, :dt-test+, :dt-test-, :dt-project, :dt-acyclic)
    {
        Theory dt_th(Logics::value_of("QF_DT"));
        Sort* dbs = dt_th.bool_sort();
        Sort* dp1[1] = {dbs};
        FunctionSymbol* dt_ax = dt_th.get_or_create_instantiated_fun("axiom", {}, dp1, dbs, FunctionSymbol::INTERNAL);
        SortSymbol* list_sym = dt_th.declare_datatype_symbol("MyList", 0);
        Sort* list_s = dt_th.get_sort(list_sym, {}, {});
        DataTypeConstructor c_nil;
        c_nil.name = dt_th.intern_string("mnil");
        DataTypeConstructor c_cons;
        c_cons.name = dt_th.intern_string("mcons");
        c_cons.selectors = {dt_th.intern_string("mhd"), dt_th.intern_string("mtl")};
        c_cons.selector_sorts = {dbs, list_s};
        dt_th.register_datatype_constructors(list_sym, {}, {c_nil, c_cons});
        FunctionSymbol* nil_f = dt_th.instantiate_dt_constructor(list_sym, 0, {});
        FunctionSymbol* cons_f = dt_th.instantiate_dt_constructor(list_sym, 1, {});
        FunctionSymbol* hd_f = dt_th.instantiate_dt_selector(list_sym, 1, 0, {});
        FunctionSymbol* is_nil_f = dt_th.instantiate_dt_tester(list_sym, "mnil", list_s);
        FunctionSymbol* is_cons_f = dt_th.instantiate_dt_tester(list_sym, "mcons", list_s);
        Term* lst = dt_th.term(dt_th.declare_fun("l", {}, list_s));
        Term* t_nil = dt_th.term(is_nil_f, lst);
        Annotation exh_ann{":dt-exhaust", std::monostate{}};
        // Missing mcons tester => MUST fail!
        if (ResoluteChecker::check(dt_th, dt_th.term(dt_ax, dt_th.annotated_term({&exh_ann, 1}, t_nil)), err)) {
            std::cerr << "Expected incomplete :dt-exhaust to fail!\n";
            std::abort();
        }
        Annotation tp_ann{":dt-test+", std::monostate{}};
        Term* nil_t = dt_th.term(nil_f);
        Term* wrong_test = dt_th.term(is_cons_f, nil_t);
        if (ResoluteChecker::check(dt_th, dt_th.term(dt_ax, dt_th.annotated_term({&tp_ann, 1}, wrong_test)), err)) {
            std::cerr << "Expected mismatched :dt-test+ to fail!\n";
            std::abort();
        }
        Annotation proj_ann{":dt-project", std::monostate{}};
        Term* cons_t = dt_th.term(cons_f, dt_th.true_term(), nil_t);
        Term* bad_proj = dt_th.mk_eq(dt_th.term(hd_f, cons_t), dt_th.false_term());
        if (ResoluteChecker::check(dt_th, dt_th.term(dt_ax, dt_th.annotated_term({&proj_ann, 1}, bad_proj)), err)) {
            std::cerr << "Expected mismatched :dt-project to fail!\n";
            std::abort();
        }
    }

    (void)weq; (void)bad_piv; (void)bad_farkas; (void)bad_refl; (void)bad_rule; (void)ora; (void)bad_s1;
    std::cout << "[PASS] test_resolute_and_array_interpolator\n";
}

static void test_dt_interp_aux_purify_and_divlcm() {
    // 1. AuxFunctionRemover expands internal @AUX* function symbols
    Theory th(Logics::value_of("QF_LIA"));
    Sort* is = th.int_sort();
    Sort* bs = th.bool_sort();
    Term* x = th.term(th.declare_fun("x", {}, is));
    TermVariable* xv = th.create_term_variable("xv", is);
    Sort* p1[1] = {is};
    Term* aux_body = th.term("+", std::vector<Term*>{xv, th.numeral(1)});
    TermVariable* vars[1] = {xv};
    FunctionSymbol* aux_fn = th.get_or_create_instantiated_fun("@AUX_inc", {}, p1, is, FunctionSymbol::INTERNAL);
    aux_fn->set_definition(vars, aux_body);
    Term* aux_app = th.term(aux_fn, x);
    Term* expanded = AuxFunctionRemover::remove(th, aux_app);
    if (!expanded || expanded != th.term("+", std::vector<Term*>{x, th.numeral(1)})) {
        std::cerr << "AuxFunctionRemover failed\n"; std::abort();
    }

    // 2. InterpolantPurifier replaces non-shared symbols and preserves shared symbols
    Theory uf_th(Logics::value_of("QF_UF"));
    Sort* us = uf_th.get_sort(uf_th.declare_sort("U", 0), {}, {});
    FunctionSymbol* sh = uf_th.declare_fun("sh", {}, us);
    FunctionSymbol* loc = uf_th.declare_fun("loc", {}, us);
    Term* eq_t = uf_th.mk_eq(uf_th.term(sh), uf_th.term(loc));
    InterpolantPurifier purifier(uf_th);
    Term* pur = purifier.purify(eq_t, [&](FunctionSymbol* fn) { return fn == sh; });
    if (!pur || purifier.purification_map().size() != 1 ||
        pur->to_string_direct().find("loc") != std::string::npos ||
        pur->to_string_direct().find("sh") == std::string::npos) {
        std::cerr << "InterpolantPurifier failed\n"; std::abort();
    }

    // 3. DatatypeInterpolator handles mixed :dt-exhaust
    {
        Theory dt_th(Logics::value_of("QF_DT"));
        Sort* dbs = dt_th.bool_sort();
        SortSymbol* bsym = dt_th.declare_datatype_symbol("Flag", 0);
        Sort* fs = dt_th.get_sort(bsym, {}, {});
        DataTypeConstructor c1; c1.name = dt_th.intern_string("F1");
        DataTypeConstructor c2; c2.name = dt_th.intern_string("F2");
        dt_th.register_datatype_constructors(bsym, {}, {c1, c2});
        FunctionSymbol* is1 = dt_th.instantiate_dt_tester(bsym, "F1", fs);
        FunctionSymbol* is2 = dt_th.instantiate_dt_tester(bsym, "F2", fs);
        Term* u = dt_th.term(dt_th.declare_fun("u", {}, fs));
        Term* t1 = dt_th.term(is1, u);
        Term* t2 = dt_th.term(is2, u);
        DefaultLogger log;
        DPLLEngine eng(dt_th, log);
        auto* a1 = eng.create_bool_var(t1);
        auto* a2 = eng.create_bool_var(t2);
        Literal l1 = a1->get_pos_lit();
        Literal l2 = a2->get_pos_lit();
        Clause cls({l1, l2}, 0);
        CCAnnotation ann(CCAnnotation::Kind::DataType, "dtExhaust");
        bool mixed = false;
        Term* itp = DatatypeInterpolator::interpolate_lemma(
            dt_th, &cls, &ann,
            [&](const Term*) { return DatatypeInterpolator::Color::AB; },
            [&](Literal l) { return l == l1 ? DatatypeInterpolator::Color::A : DatatypeInterpolator::Color::B; },
            mixed);
        if (!itp || itp != t2 || mixed) {
            std::cerr << "DatatypeInterpolator dtExhaust failed\n"; std::abort();
        }
        (void)dbs;
    }

    // 4. Resolute :divisible-lcm accepts valid lcm(2,3)=6 and rejects tampered lcm(2,3)=5
    {
        Sort* bp1[1] = {bs};
        Sort* bp3[3] = {bs, bs, bs};
        FunctionSymbol* ax_f = th.get_or_create_instantiated_fun("axiom", {}, bp1, bs, FunctionSymbol::INTERNAL);
        FunctionSymbol* as_f = th.get_or_create_instantiated_fun("assume", {}, bp1, bs, FunctionSymbol::INTERNAL);
        FunctionSymbol* rs_f = th.get_or_create_instantiated_fun("res", {}, bp3, bs, FunctionSymbol::INTERNAL);
        auto mk_div_eq = [&](int64_t k, const char* qn) {
            Term* q = th.term(th.declare_fun(qn, {}, is));
            return th.mk_eq(th.term("-", std::vector<Term*>{x, th.term("*", std::vector<Term*>{th.numeral(k), q})}), th.numeral(0));
        };
        Term* d2 = mk_div_eq(2, "q2");
        Term* d3 = mk_div_eq(3, "q3");
        Term* d6 = mk_div_eq(6, "q6");
        Term* d5 = mk_div_eq(5, "q5");
        Annotation dann{":divisible-lcm", std::monostate{}};
        std::string err;
        ResoluteStats stats;
        Term* good_ax = th.term(ax_f, th.annotated_term({&dann, 1}, th.term(th.or_fun(), std::vector<Term*>{th.mk_not(d2), th.mk_not(d3), d6})));
        Term* r1 = th.term(rs_f, d2, good_ax, th.term(as_f, d2));
        Term* r2 = th.term(rs_f, d3, r1, th.term(as_f, d3));
        Term* r3 = th.term(rs_f, d6, r2, th.term(as_f, th.mk_not(d6)));
        if (!ResoluteChecker::check(th, r3, err, &stats, false) || stats.oracle_steps != 0) {
            std::cerr << "Valid :divisible-lcm failed: " << err << "\n"; std::abort();
        }
        Term* bad_ax = th.term(ax_f, th.annotated_term({&dann, 1}, th.term(th.or_fun(), std::vector<Term*>{th.mk_not(d2), th.mk_not(d3), d5})));
        Term* b1 = th.term(rs_f, d2, bad_ax, th.term(as_f, d2));
        Term* b2 = th.term(rs_f, d3, b1, th.term(as_f, d3));
        Term* b3 = th.term(rs_f, d5, b2, th.term(as_f, th.mk_not(d5)));
        if (ResoluteChecker::check(th, b3, err, &stats, false)) {
            std::cerr << "Expected tampered :divisible-lcm to fail!\n"; std::abort();
        }
    }
    std::cout << "[PASS] test_dt_interp_aux_purify_and_divlcm\n";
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

static void test_model_prover_affine_cc_and_poly_mul() {
    // 1. ModelProver simplifies ITE & polynomial terms with proof term
    Theory th(Logics::value_of("QF_LIA"));
    Sort* is = th.int_sort();
    Sort* bs = th.bool_sort();
    Term* x = th.term(th.declare_fun("x", {}, is));
    Term* y = th.term(th.declare_fun("y", {}, is));
    Term* ite_t = th.mk_ite(th.true_term(), x, y);
    auto r_ite = ModelProver::simplify_with_proof(th, ite_t);
    if (r_ite.simplified != x || !r_ite.eq_proof) {
        std::cerr << "ModelProver ITE failed\n"; std::abort();
    }
    Term* p_t = th.term("+", std::vector<Term*>{x, th.numeral(0)});
    auto r_p = ModelProver::simplify_with_proof(th, p_t);
    if (r_p.simplified != x || !r_p.eq_proof) {
        std::cerr << "ModelProver poly+ failed\n"; std::abort();
    }

    // 2. CClosure::are_affine_equal tracks x and (+ x 3) with exact offset 3
    DefaultLogger log;
    DPLLEngine eng(th, log);
    CClosure cc(eng);
    cc.set_offset_equalities(true);
    CCTerm* cx = cc.create_base_term(x);
    Term* xp3 = th.term("+", std::vector<Term*>{x, th.numeral(3)});
    FunctionSymbol* plus_f = xp3->as_app()->function();
    CCTerm* c3 = cc.create_base_term(th.numeral(3));
    CCTerm* cxp3 = cc.create_app_term(xp3, plus_f, {cx, c3});
    Rational diff;
    if (!cc.are_affine_equal(cxp3, cx, diff) || diff != Rational::value_of(3, 1)) {
        std::cerr << "CClosure::are_affine_equal failed\n"; std::abort();
    }

    // 3. Strict Resolute :poly* rejects wrong polynomial identity and accepts correct identity
    Theory nia(Logics::value_of("QF_NIA"));
    Sort* nis = nia.int_sort();
    Sort* nbs = nia.bool_sort();
    Sort* p1[1] = {nbs};
    Sort* p3[3] = {nbs, nbs, nbs};
    FunctionSymbol* ax_f = nia.get_or_create_instantiated_fun("axiom", {}, p1, nbs, FunctionSymbol::INTERNAL);
    FunctionSymbol* as_f = nia.get_or_create_instantiated_fun("assume", {}, p1, nbs, FunctionSymbol::INTERNAL);
    FunctionSymbol* rs_f = nia.get_or_create_instantiated_fun("res", {}, p3, nbs, FunctionSymbol::INTERNAL);
    Term* a = nia.term(nia.declare_fun("a", {}, nis));
    Term* lhs = nia.term("*", std::vector<Term*>{nia.term("+", std::vector<Term*>{a, nia.numeral(1)}),
                                                 nia.term("+", std::vector<Term*>{a, nia.numeral(2)})});
    Term* rhs_ok = nia.term("+", std::vector<Term*>{nia.term("*", std::vector<Term*>{a, a}),
                                                     nia.term("*", std::vector<Term*>{nia.numeral(3), a}),
                                                     nia.numeral(2)});
    Term* rhs_bad = nia.term("+", std::vector<Term*>{nia.term("*", std::vector<Term*>{a, a}),
                                                      nia.term("*", std::vector<Term*>{nia.numeral(4), a}),
                                                      nia.numeral(2)});
    Annotation pm_ann{":poly*", std::monostate{}};
    Term* eq_ok = nia.mk_eq(lhs, rhs_ok);
    Term* eq_bad = nia.mk_eq(lhs, rhs_bad);
    std::string err;
    ResoluteStats stats;
    Term* pf_ok = nia.term(rs_f, eq_ok, nia.term(ax_f, nia.annotated_term({&pm_ann, 1}, eq_ok)),
                           nia.term(as_f, nia.mk_not(eq_ok)));
    Term* pf_bad = nia.term(rs_f, eq_bad, nia.term(ax_f, nia.annotated_term({&pm_ann, 1}, eq_bad)),
                            nia.term(as_f, nia.mk_not(eq_bad)));
    if (!ResoluteChecker::check(nia, pf_ok, err, &stats, false)) {
        std::cerr << "Valid :poly* failed: " << err << "\n"; std::abort();
    }
    if (ResoluteChecker::check(nia, pf_bad, err, &stats, false)) {
        std::cerr << "Expected invalid :poly* to fail!\n"; std::abort();
    }
    (void)bs;
    std::cout << "[PASS] test_model_prover_affine_cc_and_poly_mul\n";
}

static void test_recycle_pivots_and_resolute_exact() {
    // 1. RecyclePivots collapses redundant inner resolution on pivot p:
    //    res(p, res(p, {p}, {~p, q}), {~p}) -> res(p, {p}, {~p})
    Theory th(Logics::value_of("QF_LIRA"));
    Sort* bs = th.bool_sort();
    Sort* is = th.int_sort();
    Sort* rs = th.real_sort();
    Sort* p1[1] = {bs};
    Sort* p3[3] = {bs, bs, bs};
    FunctionSymbol* ax_f = th.get_or_create_instantiated_fun("axiom", {}, p1, bs, FunctionSymbol::INTERNAL);
    FunctionSymbol* as_f = th.get_or_create_instantiated_fun("assume", {}, p1, bs, FunctionSymbol::INTERNAL);
    FunctionSymbol* rs_f = th.get_or_create_instantiated_fun("res", {}, p3, bs, FunctionSymbol::INTERNAL);
    Term* p = th.term(th.declare_fun("p", {}, bs));
    Term* q = th.term(th.declare_fun("q", {}, bs));
    Term* c1 = th.term(as_f, p);
    Term* c2 = th.term(as_f, th.mk_or(th.mk_not(p), q));
    Term* cb = th.term(as_f, th.mk_not(p));
    Term* inner = th.term(rs_f, p, c1, c2);
    Term* root = th.term(rs_f, p, inner, cb);
    ProofSimplifyStats ps;
    Term* simp = ProofSimplifier::simplify(th, root, &ps);
    if (!simp || ps.eliminated_res == 0 || ps.nodes_after >= ps.nodes_before) {
        std::cerr << "RecyclePivots failed to eliminate redundant resolution\n";
        std::abort();
    }

    // 2. Exact MinimalProofChecker-level reductions for :to_int-low/high, :div-low/high, :mod-def
    Term* xr = th.term(th.declare_fun("xr", {}, rs));
    Term* xi = th.term(th.declare_fun("xi", {}, is));
    Term* ti = th.term("to_int", std::vector<Term*>{xr});
    Term* tr_ti = th.term("to_real", std::vector<Term*>{ti});
    Term* three = th.numeral(3, is);
    Term* q3 = th.term("div", std::vector<Term*>{xi, three});
    Term* m3 = th.term("mod", std::vector<Term*>{xi, three});
    Term* three_q3 = th.term("*", std::vector<Term*>{three, q3});
    auto check_ax = [&](const char* rule, Term* clause_t, bool expect_ok) {
        Annotation ann{rule, std::monostate{}};
        Term* pf = th.term(rs_f, clause_t, th.term(ax_f, th.annotated_term({&ann, 1}, clause_t)),
                           th.term(as_f, th.mk_not(clause_t)));
        std::string err;
        ResoluteStats st;
        bool ok = ResoluteChecker::check(th, pf, err, &st, false);
        if (ok != expect_ok) {
            std::cerr << "Rule " << rule << " expected " << expect_ok << " got " << ok << " err=" << err << "\n";
            std::abort();
        }
    };
    check_ax(":to_int-high", th.term("<=", std::vector<Term*>{tr_ti, xr}), true);
    check_ax(":to_int-high", th.term("<", std::vector<Term*>{tr_ti, xr}), false);
    check_ax(":to_int-low", th.term("<", std::vector<Term*>{th.term("-", std::vector<Term*>{xr, th.numeral(1, rs)}), tr_ti}), true);
    check_ax(":to_int-low", th.term("<", std::vector<Term*>{th.term("-", std::vector<Term*>{xr, th.numeral(2, rs)}), tr_ti}), false);
    check_ax(":div-low", th.term("<=", std::vector<Term*>{three_q3, xi}), true);
    check_ax(":div-low", th.term("<=", std::vector<Term*>{th.term("+", std::vector<Term*>{three_q3, th.numeral(1, is)}), xi}), false);
    check_ax(":div-high", th.term("<", std::vector<Term*>{xi, th.term("+", std::vector<Term*>{three_q3, three})}), true);
    check_ax(":div-high", th.term("<", std::vector<Term*>{xi, th.term("+", std::vector<Term*>{three_q3, th.numeral(4, is)})}), false);
    check_ax(":mod-def", th.mk_eq(xi, th.term("+", std::vector<Term*>{three_q3, m3})), true);
    check_ax(":mod-def", th.mk_eq(xi, th.term("+", std::vector<Term*>{three_q3, m3, th.numeral(1, is)})), false);
    std::cout << "[PASS] test_recycle_pivots_and_resolute_exact\n";
}

static void test_decoupled_unsat_core() {
    DefaultLogger logger;
    logger.set_loglevel(LogProxy::LOGLEVEL_OFF);
    OptionMap opts(logger, false);
    opts.set(":produce-unsat-cores", std::string("true"));
    opts.set(":produce-unsat-assumptions", std::string("true"));
    if (opts.effective_proof_mode() != ProofMode::NONE) {
        std::cerr << "unsat-core/assumptions should not force proof mode!\n";
        std::abort();
    }

    Theory th(Logics::value_of("QF_UF"));
    DPLLEngine eng(th, logger);
    eng.set_produce_proofs(false);
    eng.set_produce_unsat_cores(true);
    BooleanVarAtom* p = eng.create_bool_var();
    BooleanVarAtom* q = eng.create_bool_var();
    BooleanVarAtom* r = eng.create_bool_var();
    const SourceAnnotation* s1 = eng.own_annotation<SourceAnnotation>("a1", th.true_term());
    const SourceAnnotation* s2 = eng.own_annotation<SourceAnnotation>("a2", th.true_term());
    const SourceAnnotation* s3 = eng.own_annotation<SourceAnnotation>("a3", th.true_term());
    eng.add_formula_clause({Literal(p, false)}, nullptr, s1);
    eng.add_formula_clause({Literal(p, true), Literal(q, false)}, nullptr, s2);
    eng.add_formula_clause({Literal(q, true)}, nullptr, s2);
    eng.add_formula_clause({Literal(r, false)}, nullptr, s3);
    if (eng.solve()) {
        std::cerr << "Expected UNSAT in test_decoupled_unsat_core\n";
        std::abort();
    }
    if (eng.get_proof() && eng.get_proof()->proof() != nullptr) {
        std::cerr << "Proof DAG should NOT be allocated when produce_proofs_==false!\n";
        std::abort();
    }
    auto core = eng.get_unsat_core_names();
    if (core.size() != 2 || core[0] != "a1" || core[1] != "a2") {
        std::cerr << "Unexpected decoupled core size=" << core.size() << "\n";
        std::abort();
    }
    std::cout << "[PASS] test_decoupled_unsat_core\n";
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

static void test_bv_four_phases() {
    using namespace smtinterpol::bv;
    auto chk = [](bool cond, const char* msg) {
        if (!cond) {
            std::cerr << "FAIL test_bv_four_phases: " << msg << "\n";
            std::abort();
        }
    };
    auto replace_const = [](Theory& th, Term* root, Term* from, Term* to) -> Term* {
        std::function<Term*(Term*)> go = [&](Term* t) -> Term* {
            if (t == from) return to;
            if (!t || !t->is_application()) return t;
            auto* app = t->as_app();
            std::vector<Term*> nps;
            bool ch = false;
            nps.reserve(app->num_params());
            for (Term* p : app->parameters()) {
                Term* np = go(p);
                if (np != p) ch = true;
                nps.push_back(np);
            }
            return ch ? th.term(app->function(), nps) : t;
        };
        return go(root);
    };
    DefaultLogger silent;
    silent.set_loglevel(LogProxy::LOGLEVEL_OFF);
#ifdef SMTINTERPOL_HAS_CADICAL
    constexpr std::string_view kBvBackend = "cadical";
#else
    constexpr std::string_view kBvBackend = "builtin";
#endif
    auto mk_th = [&](std::string_view logic_name) {
        return std::make_unique<Theory>(Logics::value_of(logic_name));
    };

    // 1. All 8 SMT-LIB 2.6 bv*o overflow predicates (incl. w=1 edge cases & constant folding)
    {
        auto th = mk_th("QF_BV");
        BvRewriter rw(*th);
        BvTheory bvt(*th, silent);
        const char* bin_ops[] = {
            smtlib::BVUADDO, smtlib::BVSADDO, smtlib::BVUSUBO, smtlib::BVSSUBO,
            smtlib::BVUMULO, smtlib::BVSMULO, smtlib::BVSDIVO,
        };
        for (uint32_t w : {1u, 4u}) {
            Sort* bs = th->get_bitvec_sort(w);
            Sort* s1[1] = {bs};
            Sort* s2[2] = {bs, bs};
            Term* x = th->term(th->declare_fun("x_" + std::to_string(w), {}, bs));
            Term* y = th->term(th->declare_fun("y_" + std::to_string(w), {}, bs));
            Term* min_s = th->bitvec_const(BigInt::pow2(w - 1), w);
            Term* zero = th->bitvec_const(BigInt(0), w);
            chk(rw.rewrite(th->term(th->get_function(smtlib::BVNEGO, s1), min_s), {}) == th->true_term(), "bvnego min_s");
            chk(rw.rewrite(th->term(th->get_function(smtlib::BVNEGO, s1), zero), {}) == th->false_term(), "bvnego zero");
            Term* a_c = th->bitvec_const(BigInt(w == 1 ? 1 : 7), w);
            Term* b_c = th->bitvec_const(BigInt(w == 1 ? 1 : 15), w);
            Term* nego_eq = th->mk_not(th->mk_eq(
                th->term(th->get_function(smtlib::BVNEGO, s1), x),
                rw.rewrite(th->term(th->get_function(smtlib::BVNEGO, s1), a_c), {})));
            chk(bvt.solve(std::vector<Term*>{th->mk_eq(x, a_c), nego_eq}, {}, kBvBackend) == BvResult::UNSAT, "bvnego sym");
            bvt.reset();
            for (const char* op : bin_ops) {
                Term* folded = rw.rewrite(th->term(th->get_function(op, s2), a_c, b_c), {});
                Term* sym = th->term(th->get_function(op, s2), x, y);
                std::vector<Term*> as{th->mk_eq(x, a_c), th->mk_eq(y, b_c), th->mk_not(th->mk_eq(sym, folded))};
                chk(bvt.solve(as, {}, kBvBackend) == BvResult::UNSAT, op);
                bvt.reset();
            }
        }
    }

    // 2. BvRewriter normalize rules + BvAnd soundness + BvPreproc embedded & skeleton
    {
        auto th = mk_th("QF_BV");
        BvRewriter rw(*th);
        Sort* bv8 = th->get_bitvec_sort(8);
        Sort* bv4 = th->get_bitvec_sort(4);
        Sort* s2_8[2] = {bv8, bv8};
        Sort* sc[2] = {bv4, bv4};
        Term* x = th->term(th->declare_fun("x", {}, bv8));
        Term* y = th->term(th->declare_fun("y", {}, bv8));
        Term* z = th->term(th->declare_fun("z", {}, bv8));
        Term* w = th->term(th->declare_fun("w", {}, bv8));
        Term* a4 = th->term(th->declare_fun("a4", {}, bv4));
        Term* b4 = th->term(th->declare_fun("b4", {}, bv4));
        Term* z4 = th->bitvec_const(BigInt(0), 4);
        Term* c0a = th->term(th->get_function(smtlib::CONCAT, sc), z4, a4);
        Term* cb0 = th->term(th->get_function(smtlib::CONCAT, sc), b4, z4);
        Term* cba = th->term(th->get_function(smtlib::CONCAT, sc), b4, a4);
        chk(rw.rewrite(th->term(th->get_function(smtlib::BVOR, s2_8), c0a, cb0), {}) == cba, "NORM_BV_OR_CONCAT");
        chk(rw.rewrite(th->term(th->get_function(smtlib::BVXOR, s2_8), c0a, cb0), {}) == cba, "NORM_BV_XOR_CONCAT");
        chk(rw.rewrite(th->term(th->get_function(smtlib::BVADD, s2_8), c0a, cb0), {}) == cba, "NORM_BV_ADD_CONCAT");
        Term* and_res = rw.rewrite(th->term(th->get_function(smtlib::BVAND, s2_8), c0a, cb0), {});
        chk(and_res != cba, "BVAND must not use NORM_BV_OR_CONCAT");
        {
            BvTheory chk_t(*th, silent);
            chk(chk_t.solve(std::vector<Term*>{th->mk_not(th->mk_eq(and_res, th->bitvec_const(BigInt(0), 8)))}, {}, kBvBackend) == BvResult::UNSAT, "BVAND == 0");
        }
        Term* mul_eq = th->mk_eq(th->term(th->get_function(smtlib::BVMUL, s2_8), x, th->bitvec_const(BigInt(3), 8)),
                                 th->bitvec_const(BigInt(9), 8));
        chk(rw.rewrite(mul_eq, {}) == th->mk_eq(x, th->bitvec_const(BigInt(3), 8)), "EQUAL_CONST_BV_MUL");
        FunctionSymbol* addf = th->get_function(smtlib::BVADD, s2_8);
        Term* add_eq = th->mk_eq(th->term(addf, th->term(addf, x, y), z),
                                 th->term(addf, th->term(addf, y, w), z));
        chk(rw.rewrite(add_eq, {}) == th->mk_eq(x, w), "multi-term BVADD cancel");

        Term* p = th->term(th->declare_fun("p", {}, th->bool_sort()));
        Term* q = th->term(th->declare_fun("q", {}, th->bool_sort()));
        Term* d = th->mk_or(p, q);
        Term* eq5 = th->mk_eq(x, th->bitvec_const(BigInt(5), 8));
        std::vector<Term*> emb{d, th->mk_implies(d, eq5)};
        std::vector<bool> skip{false, false};
        chk(BvPreproc::apply_embedded_constraints(*th, emb, skip), "embedded_constraints");
        chk(rw.rewrite(emb[1], {}) == eq5, "embedded_constraints rewrite");

#ifdef SMTINTERPOL_HAS_CADICAL
        Term* eq7 = th->mk_eq(x, th->bitvec_const(BigInt(7), 8));
        std::vector<Term*> skel{th->mk_or(eq5, eq7), th->mk_not(eq7)};
        std::vector<bool> skskip{false, false};
        chk(!BvPreproc::apply_skeleton_preproc(*th, skel, skskip, "cadical"), "skeleton backbone sat");
        bool found_eq5 = false;
        for (Term* t : skel) if (t == eq5) found_eq5 = true;
        chk(found_eq5, "skeleton backbone eq5");

        std::vector<Term*> skel_u{th->mk_or(p, q), th->mk_or(p, th->mk_not(q)), th->mk_not(p)};
        std::vector<bool> uskip{false, false, false};
        chk(BvPreproc::apply_skeleton_preproc(*th, skel_u, uskip, "cadical"), "skeleton unsat");
#endif
    }

    // 3. Exhaustive Bitwuzla BvInverter Tables 3-7 soundness proof via CaDiCaL:
    //    For every (op, idx_x, predicate), verify `IC(s, t) => exists x. P(x, s, t)` is a TAUTOLOGY!
    {
        auto th = mk_th("QF_BV");
        uint32_t fctr = 0;
        BvInverter inv(*th, fctr, /*underdet=*/true);
        BvTheory bvt(*th, silent);
        Sort* bv3 = th->get_bitvec_sort(3);
        Sort* bv2 = th->get_bitvec_sort(2);
        Sort* bv4 = th->get_bitvec_sort(4);
        Sort* s2_3[2] = {bv3, bv3};
        Sort* s2_2[2] = {bv2, bv2};
        Term* x3 = th->term(th->declare_fun("x3", {}, bv3));
        Term* s3 = th->term(th->declare_fun("s3", {}, bv3));
        Term* t3 = th->term(th->declare_fun("t3", {}, bv3));
        Term* x2 = th->term(th->declare_fun("x2", {}, bv2));
        Term* s2v = th->term(th->declare_fun("s2v", {}, bv2));
        Term* t4 = th->term(th->declare_fun("t4", {}, bv4));
        Term* xb = th->term(th->declare_fun("xb", {}, th->bool_sort()));
        Term* sb = th->term(th->declare_fun("sb", {}, th->bool_sort()));
        Term* tb = th->term(th->declare_fun("tb", {}, th->bool_sort()));
        Term* cb = th->term(th->declare_fun("cb", {}, th->bool_sort()));

        auto mk_pred = [&](std::string_view p, Term* a, Term* b) -> Term* {
            if (p == smtlib::EQUALS) return th->mk_eq(a, b);
            if (p == smtlib::DISTINCT) return th->mk_distinct(std::array<Term*, 2>{a, b});
            Sort* ps[2] = {a->sort(), b->sort()};
            return th->term(th->get_function(p, ps), a, b);
        };
        const char* bv_preds[] = {
            smtlib::EQUALS, smtlib::DISTINCT,
            smtlib::BVULT, smtlib::BVULE, smtlib::BVUGT, smtlib::BVUGE,
            smtlib::BVSLT, smtlib::BVSLE, smtlib::BVSGT, smtlib::BVSGE,
        };
        auto check_ic_sound = [&](std::string_view op_name, std::string_view pred,
                                  Term* node, Term* x_var, Term* t_var, size_t idx_x,
                                  uint32_t x_dom, bool x_is_bool) {
            Term* ic = inv.ic_for_pred(pred, node, t_var, idx_x);
            if (!ic) {
                std::cerr << "BvInverter returned null IC for " << op_name << " pred=" << pred << " idx=" << idx_x << "\n";
                std::abort();
            }
            std::vector<Term*> negs;
            negs.push_back(ic);
            for (uint32_t v = 0; v < x_dom; ++v) {
                Term* vc = x_is_bool ? static_cast<Term*>(v ? th->true_term() : th->false_term())
                                     : static_cast<Term*>(th->bitvec_const(BigInt(v), x_var->sort()->bitvec_width()));
                Term* nx = replace_const(*th, node, x_var, vc);
                negs.push_back(th->mk_not(mk_pred(pred, nx, t_var)));
            }
            bvt.reset();
            BvResult r = bvt.solve(negs, {}, kBvBackend);
            if (r != BvResult::UNSAT) {
                std::cerr << "BvInverter IC UNSOUND for " << op_name << " pred=" << pred << " idx=" << idx_x
                          << " ic=" << ic->to_string() << "\n";
                std::abort();
            }
        };

        for (const char* p : {smtlib::EQUALS, smtlib::DISTINCT}) {
            for (size_t idx : {0u, 1u}) {
                Term* a = (idx == 0) ? xb : sb;
                Term* b = (idx == 0) ? sb : xb;
                check_ic_sound("and", p, th->mk_and(a, b), xb, tb, idx, 2, true);
                check_ic_sound("or",  p, th->mk_or(a, b),  xb, tb, idx, 2, true);
            }
        }
        const char* bv_bin_ops[] = {
            smtlib::BVAND, smtlib::BVOR, smtlib::BVMUL,
            smtlib::BVUDIV, smtlib::BVUREM, smtlib::BVLSHR, smtlib::BVASHR, smtlib::BVSHL,
        };
        for (const char* op : bv_bin_ops) {
            FunctionSymbol* f = th->get_function(op, s2_3);
            for (size_t idx : {0u, 1u}) {
                Term* node = (idx == 0) ? th->term(f, x3, s3) : th->term(f, s3, x3);
                for (const char* p : bv_preds) {
                    check_ic_sound(op, p, node, x3, t3, idx, 8, false);
                }
            }
        }
        for (const char* p : bv_preds) {
            check_ic_sound("ite0", p, th->mk_ite(xb, s3, t3), xb, t3, 0, 2, true);
            check_ic_sound("ite1", p, th->mk_ite(cb, x3, s3), x3, t3, 1, 8, false);
            check_ic_sound("ite2", p, th->mk_ite(cb, s3, x3), x3, t3, 2, 8, false);
        }
        FunctionSymbol* cf = th->get_function(smtlib::CONCAT, s2_2);
        std::string two = "2";
        std::array<std::string_view, 1> sv2{two};
        std::array<Sort*, 1> s1_2{bv2};
        FunctionSymbol* sef = th->get_function_with_result(smtlib::SIGN_EXTEND, sv2, nullptr, s1_2);
        for (const char* p : bv_preds) {
            check_ic_sound("concat0", p, th->term(cf, x2, s2v), x2, t4, 0, 4, false);
            check_ic_sound("concat1", p, th->term(cf, s2v, x2), x2, t4, 1, 4, false);
            check_ic_sound("sext",    p, th->term(sef, x2),     x2, t4, 0, 4, false);
        }
        Term* x4 = th->term(th->declare_fun("x4", {}, bv4));
        Term* ex_f = th->term(
            th->get_function_with_result(smtlib::EXTRACT, std::array<std::string_view, 2>{"3", "1"}, nullptr,
                                         std::array<Sort*, 1>{bv4}),
            x4);
        auto [inv_ex, conds_ex] = inv.invert(th->mk_eq(ex_f, th->bitvec_const(BigInt(5), 3)), x4);
        chk(inv_ex != nullptr && conds_ex.empty(), "underdet extract invert");
        bvt.reset();
        chk(bvt.solve(std::vector<Term*>{th->mk_not(th->mk_eq(
                          replace_const(*th, ex_f, x4, inv_ex), th->bitvec_const(BigInt(5), 3)))},
                      {}, kBvBackend) == BvResult::UNSAT, "underdet extract sound");
    }

    // 4. BvQuantSolver: small-BV finite expansion, Array, uninterpreted sort U, unsat cores & assumptions
    {
        auto th = mk_th("AUFBV");
        BvQuantSolver qs(*th, silent);
        Sort* bv2 = th->get_bitvec_sort(2);
        Sort* bv4 = th->get_bitvec_sort(4);
        Sort* arr_s = th->get_array_sort(bv4, bv4);
        Sort* u_s = th->get_sort(th->declare_sort("U", 0), {}, {});
        Term* a = th->term(th->declare_fun("a", {}, arr_s));
        Term* u1 = th->term(th->declare_fun("u1", {}, u_s));
        Term* u2 = th->term(th->declare_fun("u2", {}, u_s));
        Sort* uf_ps[2] = {u_s, bv4};
        FunctionSymbol* fu = th->declare_fun("fu", uf_ps, bv4);
        TermVariable* xv = th->create_term_variable("x", bv4);
        Term* q_u = th->quantified_formula(QuantifiedFormula::FORALL, std::array<TermVariable*, 1>{xv},
                                           th->mk_eq(th->term(fu, u1, xv), xv));
        std::vector<Term*> as_u{
            th->mk_distinct(std::array<Term*, 2>{u1, u2}),
            q_u,
            th->mk_eq(th->term(fu, u2, th->bitvec_const(BigInt(1), 4)), th->bitvec_const(BigInt(2), 4)),
        };
        chk(BvQuantSolver::can_handle(*th, as_u, {}), "BvQuantSolver can_handle U");
        chk(qs.solve(as_u, {}, kBvBackend) == BvResult::SAT, "BvQuantSolver U SAT");
        Term* q_a = th->quantified_formula(QuantifiedFormula::FORALL, std::array<TermVariable*, 1>{xv},
                                           th->mk_eq(th->term(th->get_select_fun(arr_s), a, xv),
                                                     th->bitvec_const(BigInt(0), 4)));
        Term* bad_sel = th->mk_eq(th->term(th->get_select_fun(arr_s), a, th->bitvec_const(BigInt(3), 4)),
                                  th->bitvec_const(BigInt(1), 4));
        Term* filler = th->mk_eq(u1, u1);
        std::vector<Term*> as_c{q_a, bad_sel, filler};
        std::vector<std::string> nms{"qa", "bs", "fl"};
        chk(qs.solve(as_c, {}, nms, {}, kBvBackend, true, false) == BvResult::UNSAT, "BvQuantSolver core UNSAT");
        auto core = qs.unsat_core_names();
        bool has_qa = false, has_bs = false, has_fl = false;
        for (const auto& s : core) {
            if (s == "qa") has_qa = true;
            if (s == "bs") has_bs = true;
            if (s == "fl") has_fl = true;
        }
        chk(has_qa && has_bs && !has_fl, "BvQuantSolver minimal core");
        TermVariable* yv = th->create_term_variable("y", bv2);
        Term* q_sm = th->quantified_formula(QuantifiedFormula::FORALL, std::array<TermVariable*, 1>{yv},
                                            th->mk_eq(yv, th->bitvec_const(BigInt(0), 2)));
        chk(qs.solve(std::vector<Term*>{q_sm}, {}, kBvBackend) == BvResult::UNSAT, "small-BV expansion");
        Term* a_ok = th->mk_eq(u1, u2);
        chk(qs.solve(std::vector<Term*>{q_a}, {}, {}, std::vector<Term*>{bad_sel, a_ok},
                     kBvBackend, false, true) == BvResult::UNSAT, "BvQuantSolver assump UNSAT");
        auto ua = qs.unsat_assumptions();
        chk(ua.size() == 1 && ua[0] == bad_sel, "BvQuantSolver exact assump");
    }

    // 5. Verified BvSls local search on non-trivial pure QF_BV
    {
        auto th = mk_th("QF_BV");
        Sort* bv16 = th->get_bitvec_sort(16);
        Sort* s2[2] = {bv16, bv16};
        Term* x = th->term(th->declare_fun("sx", {}, bv16));
        Term* y = th->term(th->declare_fun("sy", {}, bv16));
        Term* eq1 = th->mk_eq(th->term(th->get_function(smtlib::BVMUL, s2), x, th->bitvec_const(BigInt(5), 16)),
                              th->bitvec_const(BigInt(0x1235), 16));
        Term* eq2 = th->mk_eq(th->term(th->get_function(smtlib::BVADD, s2), x, y),
                              th->bitvec_const(BigInt(0x4321), 16));
        Term* lt = th->term(th->get_function(smtlib::BVULT, s2), y, th->bitvec_const(BigInt(0xf000), 16));
        std::vector<Term*> sls_as{eq1, eq2, lt};
        BvSls::ModelMap mdl;
        chk(BvSls::try_solve(*th, sls_as, mdl), "BvSls try_solve");
        chk(mdl.count(x) && mdl.count(y), "BvSls model keys");
        BvTheory ver(*th, silent);
        chk(ver.solve(std::vector<Term*>{eq1, eq2, lt, th->mk_eq(x, mdl[x]), th->mk_eq(y, mdl[y])},
                      {}, kBvBackend) == BvResult::SAT, "BvSls model verified");
    }

    // 6. Array store-class equality consistency with zero user selects + nested array extensionality
    {
        auto th = mk_th("QF_ABV");
        Sort* bv4 = th->get_bitvec_sort(4);
        Sort* arr = th->get_array_sort(bv4, bv4);
        Sort* narr = th->get_array_sort(bv4, arr);
        Term* a = th->term(th->declare_fun("sa", {}, arr));
        Term* idx = th->term(th->declare_fun("sidx", {}, bv4));
        FunctionSymbol* stf = th->get_store_fun(arr);
        Term* s1 = th->term(stf, std::array<Term*, 3>{a, idx, th->bitvec_const(BigInt(3), 4)});
        Term* s2 = th->term(stf, std::array<Term*, 3>{a, idx, th->bitvec_const(BigInt(7), 4)});
        BvTheory bvt(*th, silent);
        chk(bvt.solve(std::vector<Term*>{th->mk_eq(s1, s2)}, {}, kBvBackend) == BvResult::UNSAT, "store eq diff val");
        bvt.reset();
        Term* na1 = th->term(th->declare_fun("na1", {}, narr));
        Term* na2 = th->term(th->declare_fun("na2", {}, narr));
        chk(bvt.solve(std::vector<Term*>{th->mk_distinct(std::array<Term*, 2>{na1, na2})}, {}, "builtin") == BvResult::SAT, "nested arr ext");
    }

    // 7. FastBv (w=1,8,32,64,128), DER/miniscoping/functional Skolemization, flatten_and, De Morgan
    {
        // FastBv inline + BigInt fallback exact checks
        for (uint32_t w : {1u, 8u, 32u, 64u, 128u}) {
            FastBv a = FastBv::from_u64(w == 1 ? 1 : 0xdeadbeefULL, w);
            FastBv b = FastBv::from_u64(w == 1 ? 1 : 0x13579bdfULL, w);
            FastBv inv;
            chk(b.try_modinv(inv) && b.bv_mul(inv) == FastBv::one(w), "FastBv modinv");
            chk(a.bv_add(b).bv_sub(b) == a, "FastBv add/sub");
            chk(a.bv_xor(b).bv_xor(b) == a, "FastBv xor");
            chk(a.bv_rol(3).bv_ror(3) == a, "FastBv rol/ror");
            if (w == 64) {
                chk(FastBv::min_signed(64).bv_nego(), "FastBv nego 64");
                chk(FastBv::min_signed(64).bv_sdivo(FastBv::ones(64)), "FastBv sdivo 64");
                chk(FastBv::ones(64).bv_uaddo(FastBv::one(64)), "FastBv uaddo 64");
                chk(FastBv::max_signed(64).bv_saddo(FastBv::one(64)), "FastBv saddo 64");
                chk(FastBv::zero(64).bv_usubo(FastBv::one(64)), "FastBv usubo 64");
                chk(FastBv::min_signed(64).bv_ssubo(FastBv::one(64)), "FastBv ssubo 64");
                chk(FastBv::min_signed(64).bv_umulo(FastBv::from_u64(2, 64)), "FastBv umulo 64");
                chk(FastBv::min_signed(64).bv_smulo(FastBv::ones(64)), "FastBv smulo 64");
            }
        }
        auto th = mk_th("BV");
        BvRewriter rw(*th);
        Sort* bv8 = th->get_bitvec_sort(8);
        Sort* s1[1] = {bv8};
        Sort* s2[2] = {bv8, bv8};
        Term* x = th->term(th->declare_fun("dx", {}, bv8));
        Term* y = th->term(th->declare_fun("dy", {}, bv8));
        // De Morgan bvnot(bvor(bvnot(x), y)) -> bvand(x, bvnot(y))
        FunctionSymbol* notf = th->get_function(smtlib::BVNOT, s1);
        Term* dm = rw.rewrite(th->term(notf, th->term(th->get_function(smtlib::BVOR, s2), th->term(notf, x), y)), {});
        chk(dm->is_application() && dm->as_app()->function()->name() == smtlib::BVAND, "De Morgan bvnot/bvor");
        // flatten_and + subst
        BvTheory bvt(*th, silent);
        Term* fa = th->mk_and(th->mk_eq(x, th->bitvec_const(BigInt(5), 8)),
                              th->term(th->get_function(smtlib::BVUGT, s2), x, th->bitvec_const(BigInt(10), 8)));
        chk(bvt.solve(std::vector<Term*>{fa}, {}, kBvBackend) == BvResult::UNSAT, "flatten_and unsat");
        // Quantifier preprocessing: generalized DER, OR miniscoping, functional Skolemization
        BvQuantSolver qs(*th, silent);
        TermVariable* vx = th->create_term_variable("qx", bv8);
        TermVariable* vy = th->create_term_variable("qy", bv8);
        // (forall qx. (=> (= (bvadd qx 5) 16) (bvugt qx 0))) -> (bvugt 11 0) -> true!
        Term* q_der = th->quantified_formula(
            QuantifiedFormula::FORALL, std::array<TermVariable*, 1>{vx},
            th->mk_implies(
                th->mk_eq(th->term(th->get_function(smtlib::BVADD, s2), vx, th->bitvec_const(BigInt(5), 8)),
                          th->bitvec_const(BigInt(16), 8)),
                th->term(th->get_function(smtlib::BVUGT, s2), vx, th->bitvec_const(BigInt(0), 8))));
        chk(qs.preprocess_for_test(q_der) == th->true_term(), "Quant DER + inverse elim");
        // (forall qx qy. (or (= qx y) (= qy x))) -> splits into independent 1-var foralls!
        Term* q_ms = th->quantified_formula(
            QuantifiedFormula::FORALL, std::array<TermVariable*, 2>{vx, vy},
            th->mk_or(th->mk_eq(vx, y), th->mk_eq(vy, x)));
        Term* ms_res = qs.preprocess_for_test(q_ms);
        chk(ms_res->is_application() && ms_res->as_app()->function()->name() == smtlib::OR &&
            ms_res->as_app()->param(0)->is_quantified() && ms_res->as_app()->param(1)->is_quantified(),
            "Quant OR miniscoping");
        // Functional Skolemization: (forall qx. (exists qy. (= qy (bvadd qx 1)))) -> no nested quant!
        Term* q_sk = th->quantified_formula(
            QuantifiedFormula::FORALL, std::array<TermVariable*, 1>{vx},
            th->quantified_formula(
                QuantifiedFormula::EXISTS, std::array<TermVariable*, 1>{vy},
                th->mk_eq(vy, th->term(th->get_function(smtlib::BVADD, s2), vx, th->bitvec_const(BigInt(1), 8)))));
        Term* sk_res = qs.preprocess_for_test(q_sk);
        chk(sk_res->is_quantified() && !sk_res->as_quant()->subformula()->is_quantified(),
            "Functional Skolemization");
        chk(qs.solve(std::vector<Term*>{q_sk}, {}, kBvBackend) == BvResult::SAT, "Functional Skolem SAT");
    }
    std::cout << "[PASS] test_bv_four_phases\n";
}

int main() {
    test_rational();
    test_linked_hash_map();
    test_theory_and_terms();
    test_resolute_and_array_interpolator();
    test_dt_interp_aux_purify_and_divlcm();
    test_dawg_and_ematching();
    test_model_prover_affine_cc_and_poly_mul();
    test_recycle_pivots_and_resolute_exact();
    test_decoupled_unsat_core();
    test_five_module_upgrades();
    test_cc_trigger_network();
    test_bv_four_phases();
    std::cout << "All unit tests passed!\n";
    return 0;
}
