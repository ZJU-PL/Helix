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
#include "proof/alethe_proof.hpp"
#include "proof/model_prover.hpp"
#include "proof/proof_engine.hpp"
#include "proof/proof_simplifier.hpp"
#include "proof/proof_tracker.hpp"
#include "proof/resolute_rules.hpp"
#include "smtlib2/helix_solver.hpp"
#include "smtlib2/smtlib2_parser.hpp"
#include "theory/bv/bv_inverter.hpp"
#include "theory/bv/bv_preproc.hpp"
#include "theory/bv/bv_rewriter.hpp"
#include "theory/bv/bv_sls.hpp"
#include "theory/bv/bv_theory.hpp"
#include "theory/bv/bv_quant.hpp"
#include "theory/cclosure/cc_triggers.hpp"
#include "theory/cclosure/cclosure.hpp"
#include "theory/cclosure/datatype_theory.hpp"
#include "theory/quant/dawg.hpp"
#include "theory/quant/ematching.hpp"
#include "util/linked_hash_map.hpp"
#include "util/logger.hpp"

#include <cassert>
#include <iostream>
#include <vector>

using namespace helix;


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
        // Strict negative checks for :dt-cons, :dt-match, :dt-acyclic.
        Term* lst2 = dt_th.term(dt_th.declare_fun("l2", {}, list_s));
        Annotation cons_ann{":dt-cons", std::monostate{}};
        Annotation match_ann{":dt-match", std::monostate{}};
        Annotation acyc_ann{":dt-acyclic", std::monostate{}};
        if (ResoluteChecker::check(dt_th, dt_th.term(dt_ax, dt_th.annotated_term({&cons_ann, 1},
                dt_th.term(dt_th.not_fun(), dt_th.mk_eq(nil_t, nil_t)))), err)) {
            std::cerr << "Expected identical-ctor :dt-cons to fail!\n"; std::abort();
        }
        if (ResoluteChecker::check(dt_th, dt_th.term(dt_ax, dt_th.annotated_term({&match_ann, 1},
                dt_th.mk_eq(lst, nil_t))), err)) {
            std::cerr << "Expected bogus :dt-match without tester to fail!\n"; std::abort();
        }
        if (ResoluteChecker::check(dt_th, dt_th.term(dt_ax, dt_th.annotated_term({&acyc_ann, 1},
                dt_th.term(dt_th.not_fun(), dt_th.mk_eq(lst, lst2)))), err)) {
            std::cerr << "Expected cycle-free :dt-acyclic to fail!\n"; std::abort();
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
        Clause* cls = eng.make_temp_clause({l1, l2});
        CCAnnotation ann(CCAnnotation::Kind::DataType, "dtExhaust");
        bool mixed = false;
        Term* itp = DatatypeInterpolator::interpolate_lemma(
            dt_th, cls, &ann,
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

static void test_alethe_export_and_check() {
    auto chk = [](bool cond, const char* msg) {
        if (!cond) { std::cerr << "FAIL [alethe]: " << msg << "\n"; std::abort(); }
    };
    struct ErrLog : LogProxy {
        std::string errs;
        void log(int level, const std::string& msg) override {
            if (level <= LOGLEVEL_ERROR) errs += msg + "\n";
        }
    };
    auto run_alethe = [&](const std::string& smt, bool require_no_hole, AletheStats& out_stats) -> std::string {
        ErrLog log;
        OptionMap opts(log, false);
        opts.set(":print-success", false);
        opts.set(":produce-proofs", true);
        opts.set(":proof-check-mode", true);
        opts.set(":proof-format", std::string("alethe"));
        std::ostringstream out;
        HelixSolver solver(opts);
        SMTLIB2Parser parser(solver, opts, out);
        parser.parse_string(smt);
        chk(log.errs.empty(), log.errs.c_str());
        std::string s = out.str();
        chk(s.rfind("unsat\n", 0) == 0, ("expected unsat, got: " + s).c_str());
        std::string pf = s.substr(6);
        std::string err;
        chk(AletheProof::check(pf, err, &out_stats, !require_no_hole),
            ("AletheProof::check failed: " + err + "\nProof:\n" + pf).c_str());
        return pf;
    };

    // 1. Option default and validation
    {
        ErrLog log;
        OptionMap opts(log, false);
        chk(opts.proof_format() == "resolute", "default :proof-format should be resolute");
        opts.set_from_string(":proof-format", "alethe");
        chk(opts.proof_format() == "alethe", ":proof-format set alethe failed");
        bool threw = false;
        try { opts.set_from_string(":proof-format", "invalid"); }
        catch (const SMTLIBException&) { threw = true; }
        chk(threw, "invalid :proof-format must throw");
    }

    // 2. QF_UF congruence + resolution (zero holes)
    {
        AletheStats st;
        std::string pf = run_alethe(R"(
            (set-logic QF_UF)
            (declare-sort U 0)
            (declare-fun f (U) U)
            (declare-const a U)
            (declare-const b U)
            (assert (= a b))
            (assert (not (= (f a) (f b))))
            (check-sat)
            (get-proof)
        )", true, st);
        chk(st.hole_steps == 0, "QF_UF Alethe proof should have 0 holes");
        chk(pf.find("eq_congruent") != std::string::npos, "expected eq_congruent in QF_UF Alethe proof");
        chk(pf.find("(cl)") != std::string::npos, "expected final empty clause (cl)");
    }

    // 3. QF_LRA Farkas -> la_generic with explicit rational :args (zero holes)
    {
        AletheStats st;
        std::string pf = run_alethe(R"(
            (set-logic QF_LRA)
            (declare-const x Real)
            (declare-const y Real)
            (assert (<= (+ (* 2.0 x) y) 3.0))
            (assert (>= x 2.0))
            (assert (>= y 0.0))
            (check-sat)
            (get-proof)
        )", true, st);
        chk(st.hole_steps == 0, "QF_LRA Alethe proof should have 0 holes");
        chk(pf.find("la_generic") != std::string::npos, "expected la_generic in QF_LRA Alethe proof");
    }

    // 4. Propositional (check-sat-assuming) with boolean rules & subproof (zero holes)
    {
        AletheStats st;
        std::string pf = run_alethe(R"(
            (set-logic ALL)
            (declare-const p Bool)
            (declare-const q Bool)
            (check-sat-assuming ((and p q) (not (or p q))))
            (get-proof)
        )", true, st);
        chk(st.hole_steps == 0, "propositional assumption Alethe proof should have 0 holes");
        chk(pf.find("resolution") != std::string::npos, "expected resolution step");
    }

    // 5. Array select-over-store-same -> arrays_idx (zero holes)
    {
        AletheStats st;
        std::string pf = run_alethe(R"(
            (set-logic QF_AX)
            (declare-sort I 0)
            (declare-sort E 0)
            (declare-const a (Array I E))
            (declare-const i I)
            (declare-const v E)
            (assert (not (= (select (store a i v) i) v)))
            (check-sat)
            (get-proof)
        )", true, st);
        chk(st.hole_steps == 0, "selectstore1 Alethe proof should have 0 holes");
        chk(pf.find("arrays_idx") != std::string::npos, "expected arrays_idx");
    }

    // 6. Negative checker tests
    {
        std::string err;
        chk(!AletheProof::check("(step t0 (cl) :rule hole)\n", err, nullptr, false),
            "hole must fail strict check");
        chk(AletheProof::check("(step t0 (cl) :rule hole)\n", err, nullptr, true),
            "hole must pass non-strict check");
        chk(!AletheProof::check("(step t0 (cl) :rule resolution :premises (a0 a1))\n", err, nullptr, true),
            "dangling premise must fail");
        chk(!AletheProof::check("(assume a0 p)\n(assume a1 (not p))\n(step t0 (cl q) :rule resolution :premises (a0 a1))\n", err, nullptr, true),
            "bad resolution conclusion must fail");
        chk(!AletheProof::check("(assume a0 p)\n", err, nullptr, true),
            "non-empty final clause must fail");
    }

    std::cout << "[PASS] test_alethe_export_and_check\n";
}

static void test_dt_backtrack_soundness() {
    auto chk = [](bool cond, const char* msg) {
        if (!cond) {
            std::cerr << "test_dt_backtrack_soundness FAILED: " << msg << "\n";
            std::abort();
        }
    };
    auto count_dt_rule = [](const DPLLEngine& eng, std::string_view rule) {
        size_t cnt = 0;
        for (Clause* c : eng.clauses()) {
            if (!c || !c->annotation) continue;
            if (auto* cca = dynamic_cast<const CCAnnotation*>(c->annotation)) {
                if (cca->kind() == CCAnnotation::Kind::DataType && cca->rule() == rule) ++cnt;
            }
        }
        return cnt;
    };

    Theory th(Logics::value_of("ALL"));
    Sort* is = th.int_sort();
    SortSymbol* psym = th.declare_datatype_symbol("Pair", 0);
    Sort* ps = th.get_sort(psym, {}, {});
    DataTypeConstructor mk;
    mk.name = th.intern_string("MkPair");
    mk.selectors = {th.intern_string("fst"), th.intern_string("snd")};
    mk.selector_sorts = {is, is};
    DataTypeConstructor nil_c;
    nil_c.name = th.intern_string("Empty");
    th.register_datatype_constructors(psym, {}, {mk, nil_c});

    Sort* mk_p[2] = {is, is};
    Sort* p1[1] = {ps};
    FunctionSymbol* mk_f = th.get_function_with_result("MkPair", {}, ps, mk_p);
    FunctionSymbol* nil_f = th.get_function_with_result("Empty", {}, ps, {});
    FunctionSymbol* fst_f = th.get_function_with_result("fst", {}, is, p1);
    std::string_view is_idx[1] = {"MkPair"};
    FunctionSymbol* is_mk_f = th.get_function_with_result(smtlib::IS, is_idx, th.bool_sort(), p1);

    DefaultLogger log;
    DPLLEngine eng(th, log);
    CClosure cc(eng);
    DataTypeTheory dt(cc);

    auto mk_base = [&](const char* name, Sort* s) {
        Term* t = th.term(th.declare_fun(name, {}, s));
        return std::pair<Term*, CCTerm*>{t, cc.create_base_term(t)};
    };
    auto [tx, cx] = mk_base("x", is);
    auto [ty, cy] = mk_base("y", is);
    auto [tu, cu] = mk_base("u", is);
    auto [tv, cv] = mk_base("v", is);
    auto [tp, cp] = mk_base("p", ps);
    dt.register_dt_term(cp);

    Term* t_c1 = th.term(mk_f, tx, ty);
    Term* t_c2 = th.term(mk_f, tu, tv);
    Term* t_nil = th.term(nil_f);
    Term* t_fst = th.term(fst_f, tp);
    Term* t_is = th.term(is_mk_f, tp);

    CCAppTerm* c1 = cc.create_app_term(t_c1, mk_f, {cx, cy});
    CCAppTerm* c2 = cc.create_app_term(t_c2, mk_f, {cu, cv});
    CCAppTerm* cnil = cc.create_app_term(t_nil, nil_f, {});
    CCAppTerm* cfst = cc.create_app_term(t_fst, fst_f, {cp});
    CCAppTerm* cis = cc.create_app_term(t_is, is_mk_f, {cp});
    dt.register_constructor(c1);
    dt.register_constructor(c2);
    dt.register_constructor(cnil);
    dt.register_selector(cfst);
    dt.register_tester(cis, "MkPair");

    CCEquality* eq_c1_nil = cc.create_equality(c1, cnil);
    CCEquality* eq_c1_c2 = cc.create_equality(c1, c2);
    CCEquality* eq_x_u = cc.create_equality(cx, cu);
    CCEquality* eq_y_v = cc.create_equality(cy, cv);
    CCEquality* eq_p_c1 = cc.create_equality(cp, c1);
    CCEquality* eq_fst_x = cc.create_equality(cfst, cx);
    CCEquality* eq_is_t = cc.create_equality(cis, cc.true_cc());

    auto push_lits = [&](std::initializer_list<Literal> ls) {
        cc.increased_decide_level(1);
        for (Literal l : ls) {
            Clause* cf = cc.set_literal(l);
            chk(!cf, "unexpected CC conflict while setting test literal");
        }
    };
    auto pop_lits = [&](std::initializer_list<Literal> ls) {
        std::vector<Literal> v(ls.begin(), ls.end());
        for (auto it = v.rbegin(); it != v.rend(); ++it) {
            cc.backtrack_literal(*it);
        }
        cc.decreased_decide_level(0);
    };

    // 1. dtDisjoint must fire again after backtracking without pop().
    push_lits({eq_c1_nil->get_pos_lit()});
    chk(dt.checkpoint() != nullptr, "first dtDisjoint conflict missing");
    pop_lits({eq_c1_nil->get_pos_lit()});
    push_lits({eq_c1_nil->get_pos_lit()});
    chk(dt.checkpoint() != nullptr, "second dtDisjoint conflict suppressed across backtrack");
    pop_lits({eq_c1_nil->get_pos_lit()});

    // 2. dtInject must NOT poison inj_seen_ when args already coincide on branch 1,
    //    and must emit clauses for both fields (fst and snd) on branch 2.
    push_lits({eq_c1_c2->get_pos_lit(), eq_x_u->get_pos_lit(), eq_y_v->get_pos_lit()});
    chk(!dt.checkpoint(), "unexpected conflict when MkPair args already match");
    chk(count_dt_rule(eng, "dtInject") == 0, "should not emit dtInject when args already match");
    pop_lits({eq_c1_c2->get_pos_lit(), eq_x_u->get_pos_lit(), eq_y_v->get_pos_lit()});
    push_lits({eq_c1_c2->get_pos_lit()});
    chk(!dt.checkpoint(), "unexpected conflict on branch 2 dtInject");
    chk(count_dt_rule(eng, "dtInject") == 2, "expected both dtInject clauses after backtrack");
    pop_lits({eq_c1_c2->get_pos_lit()});

    // 3. dtProject must NOT poison sel_axiom_seen_ when selector already matches on branch 1.
    push_lits({eq_p_c1->get_pos_lit(), eq_fst_x->get_pos_lit()});
    chk(!dt.checkpoint(), "unexpected conflict when fst(p) already equals x");
    chk(count_dt_rule(eng, "dtProject") == 0, "should not emit dtProject when already equal");
    pop_lits({eq_p_c1->get_pos_lit(), eq_fst_x->get_pos_lit()});
    push_lits({eq_p_c1->get_pos_lit()});
    chk(!dt.checkpoint(), "unexpected conflict on branch 2 dtProject");
    chk(count_dt_rule(eng, "dtProject") == 1, "expected dtProject clause after backtrack");
    pop_lits({eq_p_c1->get_pos_lit()});

    // 4. dtTester must NOT poison test_axiom_seen_ when tester already matches on branch 1.
    auto [tp2, cp2] = mk_base("p2", ps);
    dt.register_dt_term(cp2);
    Term* t_is2 = th.term(is_mk_f, tp2);
    CCAppTerm* cis2 = cc.create_app_term(t_is2, is_mk_f, {cp2});
    dt.register_tester(cis2, "MkPair");
    CCEquality* eq_p2_c1 = cc.create_equality(cp2, c1);
    CCEquality* eq_is2_t = cc.create_equality(cis2, cc.true_cc());
    size_t test_base = count_dt_rule(eng, "dtTester");
    push_lits({eq_p2_c1->get_pos_lit(), eq_is2_t->get_pos_lit()});
    chk(!dt.checkpoint(), "unexpected conflict when (is MkPair p2) already true");
    chk(count_dt_rule(eng, "dtTester") == test_base, "should not emit dtTester when already equal");
    pop_lits({eq_p2_c1->get_pos_lit(), eq_is2_t->get_pos_lit()});
    push_lits({eq_p2_c1->get_pos_lit()});
    chk(!dt.checkpoint(), "unexpected conflict on branch 2 dtTester");
    chk(count_dt_rule(eng, "dtTester") == test_base + 1, "expected dtTester clause after backtrack");
    pop_lits({eq_p2_c1->get_pos_lit()});
    (void)cis;
    (void)eq_is_t;

    // 5. End-to-end QF_DT check under both default and :produce-proofs true / :core-preproc false.
    const std::string smt = R"(
        (set-logic QF_DT)
        (declare-datatypes ((Nat 0) (Pair 0)) (((Z) (S (pred Nat))) ((MkPair (fst Nat) (snd Nat)) (Empty))))
        (declare-const p Pair)
        (declare-const x Nat)
        (declare-const y Nat)
        (declare-const u Nat)
        (declare-const v Nat)
        (declare-const b Bool)
        (assert (= p (MkPair x y)))
        (assert (=> b (and (= x u) (= y v) (= (fst p) x) ((_ is MkPair) p) (= (MkPair x y) Empty))))
        (assert (=> (not b) (and (= (MkPair x y) (MkPair u v))
                                 (or (not (= x u)) (not (= y v)) (not (= (fst p) x)) (not ((_ is MkPair) p))))))
        (check-sat)
    )";
    for (bool proof_no_pre : {false, true}) {
        DefaultLogger qlog;
        OptionMap opts(qlog, false);
        opts.set(":print-success", false);
        if (proof_no_pre) {
            opts.set(":produce-proofs", true);
            opts.set(":core-preproc", false);
        }
        std::ostringstream out;
        HelixSolver solver(opts);
        SMTLIB2Parser parser(solver, opts, out);
        parser.parse_string(smt);
        chk(out.str().rfind("unsat\n", 0) == 0,
            ("QF_DT end-to-end expected unsat, got: " + out.str()).c_str());
    }

    std::cout << "[PASS] test_dt_backtrack_soundness\n";
}

static void test_root_resolute_dag_rpi_gcd_and_array_strictness() {
    auto chk = [](bool cond, const char* msg) {
        if (!cond) {
            std::cerr << "test_root_resolute_dag_rpi_gcd_and_array_strictness FAILED: " << msg << "\n";
            std::abort();
        }
    };

    // 1. Full-DAG RecyclePivots soundness with shared `indeg > 1` node.
    {
        Theory th(Logics::value_of("QF_UF"));
        Sort* bs = th.bool_sort();
        Sort* p1[1] = {bs};
        Sort* p3[3] = {bs, bs, bs};
        FunctionSymbol* f_ass = th.get_or_create_instantiated_fun("assume", {}, p1, bs, FunctionSymbol::INTERNAL);
        FunctionSymbol* f_res = th.get_or_create_instantiated_fun("res", {}, p3, bs, FunctionSymbol::INTERNAL);
        Term* a = th.term(th.declare_fun("a", {}, bs));
        Term* b = th.term(th.declare_fun("b", {}, bs));
        Term* na = th.term(th.not_fun(), a);
        Term* nb = th.term(th.not_fun(), b);
        // Shared node `s`: (or a b)
        Term* s = th.term(f_ass, th.term(th.or_fun(), a, b));
        Term* n_a = th.term(f_ass, na);
        Term* n_b = th.term(f_ass, nb);
        // Branch 1 resolves `a` against `s` -> (b)
        Term* r1 = th.term(f_res, a, s, n_a);
        // Branch 2 resolves `b` against `s` -> (a), then resolves `a` -> (not b) via `r1`?
        // Construct diamond: root resolves `b` on `r1` and `(or (not b) a)` resolved with `n_a`!
        Term* c_nba = th.term(f_ass, th.term(th.or_fun(), nb, a));
        Term* r2 = th.term(f_res, a, c_nba, n_a); // (not b)
        Term* r_root = th.term(f_res, b, r1, r2); // ()
        // Also wrap a redundant pivot on `a` over a shared node `sh = (res b s n_b)` -> (a):
        Term* sh = th.term(f_res, b, s, n_b); // (a)
        Term* top1 = th.term(f_res, a, sh, n_a); // ()
        // Reuse `r1` in two parents where safe literal sets differ (`{b}` vs `{}` -> intersection `{}`).
        Term* r_dup = th.term(f_res, b, r1, th.term(f_res, a, th.term(f_res, b, r1, n_b), n_a));
        (void)r_root;
        (void)r_dup;
        Term* simp = ProofSimplifier::simplify(th, top1);
        std::string err;
        chk(ProofEngine::check_resolute_proof(th, simp, err, nullptr, false),
            ("Full-DAG RPI must remain valid: " + err).c_str());

        // Strict diamond test (`indeg == 2` with conflicting safe sets on the two branches):
        //   s  = (or a b)           (used by both d1 and d2)
        //   d1 = res(a, s, ~a)      -> (b)
        //   d2 = res(b, s, ~b)      -> (a)
        //   d3 = res(a, d2, ~a|~b)  -> (~b)
        //   root = res(b, d1, d3)   -> ()
        Term* c_nanb = th.term(f_ass, th.term(th.or_fun(), na, nb));
        Term* d1 = th.term(f_res, a, s, n_a);
        Term* d2 = th.term(f_res, b, s, n_b);
        Term* d3 = th.term(f_res, a, d2, c_nanb);
        Term* p_top = th.term(f_res, b, d1, d3);
        Term* simp2 = ProofSimplifier::simplify(th, p_top);
        chk(ProofEngine::check_resolute_proof(th, simp2, err, nullptr, false),
            ("Diamond RPI must remain valid: " + err).c_str());
    }

    // 2. End-to-end Alethe export & check for Clausifier (`=>`/`xor`/`ite`/`=`/`distinct`),
    //    CC with `ite`, array `readOverWeakEQ` / `weakeqExt`, and integer GCD (`:total-int` + 2x `:farkas`).
    auto run_alethe_check = [&](const std::string& smt, bool expect_zero_holes, const char* tag) {
        DefaultLogger log;
        OptionMap opts(log, false);
        opts.set(":print-success", false);
        opts.set(":produce-proofs", true);
        opts.set(":proof-format", "alethe");
        opts.set(":proof-check-mode", true);
        std::ostringstream out;
        HelixSolver solver(opts);
        SMTLIB2Parser parser(solver, opts, out);
        parser.parse_string(smt);
        chk(out.str().rfind("unsat\n", 0) == 0,
            (std::string(tag) + ": expected unsat, got " + out.str()).c_str());
        std::string alethe = solver.get_proof_string();
        std::string err;
        AletheStats st;
        chk(AletheProof::check(alethe, err, &st, true),
            (std::string(tag) + ": Alethe check failed: " + err).c_str());
        if (expect_zero_holes) {
            chk(st.hole_steps == 0,
                (std::string(tag) + ": expected 0 holes, got " + std::to_string(st.hole_steps)).c_str());
        }
    };

    run_alethe_check(R"(
        (set-logic QF_UF)
        (declare-sort U 0)
        (declare-fun f (U) U)
        (declare-const a U)
        (declare-const b U)
        (declare-const c Bool)
        (assert (distinct a b))
        (assert (= (ite c a b) b))
        (assert (=> (not c) false))
        (assert (xor c (= a b)))
        (assert (not (= (f (ite c a b)) (f b))))
        (check-sat)
    )", true, "uf_ite_xor_distinct");

    run_alethe_check(R"(
        (set-logic QF_LIA)
        (declare-const x Int)
        (declare-const y Int)
        (assert (= (* 4 (+ x y)) 7))
        (check-sat)
    )", true, "lia_gcd_root");

    run_alethe_check(R"(
        (set-logic QF_AX)
        (declare-sort I 0)
        (declare-sort E 0)
        (declare-const a (Array I E))
        (declare-const b (Array I E))
        (declare-const i I)
        (declare-const j I)
        (declare-const k I)
        (declare-const v E)
        (assert (= b (store a i v)))
        (assert (not (= i k)))
        (assert (not (= (select a k) (select b k))))
        (check-sat)
    )", true, "ax_read_over_weakeq");

    // 3. Strict ResoluteChecker rejection of bogus unit array axioms.
    {
        Theory th(Logics::value_of("QF_AX"));
        Sort* is = th.get_sort(th.declare_sort("I", 0), {}, {});
        Sort* es = th.get_sort(th.declare_sort("E", 0), {}, {});
        Sort* ie[2] = {is, es};
        Sort* as = th.get_sort(smtlib::ARRAY, {}, ie);
        Sort* bs = th.bool_sort();
        Sort* p1[1] = {bs};
        FunctionSymbol* f_ax = th.get_or_create_instantiated_fun("axiom", {}, p1, bs, FunctionSymbol::INTERNAL);
        Term* a = th.term(th.declare_fun("a", {}, as));
        Term* b = th.term(th.declare_fun("b", {}, as));
        Term* i = th.term(th.declare_fun("i", {}, is));
        Term* j = th.term(th.declare_fun("j", {}, is));
        Term* v = th.term(th.declare_fun("v", {}, es));
        Term* w = th.term(th.declare_fun("w", {}, es));
        Term* sto = th.term(th.get_store_fun(as), a, i, v);
        Term* sel_i = th.term(th.get_select_fun(as), sto, i);
        Term* sel_j = th.term(th.get_select_fun(as), sto, j);
        Term* sel_aj = th.term(th.get_select_fun(as), a, j);
        auto mk_ax = [&](std::string_view rule, Term* body) {
            std::vector<Annotation> anns(1);
            anns[0].key = th.intern_string(rule);
            anns[0].value = std::monostate{};
            return th.term(f_ax, th.annotated_term(anns, body));
        };
        std::string err;
        // Bogus :selectstore1 with wrong value `w != v`.
        Term* bad_ss1 = mk_ax(":selectstore1", th.mk_eq(sel_i, w));
        chk(!ProofEngine::check_resolute_proof(th, bad_ss1, err, nullptr, false),
            "Bogus :selectstore1 must be rejected");
        // Bogus :selectstore2 with wrong index guard `(= i i)`.
        Term* bad_ss2 = mk_ax(":selectstore2", th.term(th.or_fun(), th.mk_eq(i, i), th.mk_eq(sel_j, sel_aj)));
        chk(!ProofEngine::check_resolute_proof(th, bad_ss2, err, nullptr, false),
            "Bogus :selectstore2 must be rejected");
        // Bogus :const with unrelated value `w`.
        Sort* es_arr[1] = {es};
        FunctionSymbol* const_fn = th.get_function_with_result(smtlib::CONST_SYM, {}, as, es_arr);
        Term* con = th.term(const_fn, v);
        Term* bad_c = mk_ax(":const", th.mk_eq(th.term(th.get_select_fun(as), con, i), w));
        chk(!ProofEngine::check_resolute_proof(th, bad_c, err, nullptr, false),
            "Bogus :const must be rejected");
        // Bogus :extdiff without `@diff(a, b)`.
        Term* bad_ed = mk_ax(":extdiff",
                             th.term(th.or_fun(), th.mk_eq(a, b),
                                     th.term(th.not_fun(), th.mk_eq(th.term(th.get_select_fun(as), a, i),
                                                                    th.term(th.get_select_fun(as), b, i)))));
        chk(!ProofEngine::check_resolute_proof(th, bad_ed, err, nullptr, false),
            "Bogus :extdiff must be rejected");
    }

    // 5) 3-arg :distinct+ Alethe lowering + strict @ite.* proxy verification.
    {
        DefaultLogger logger;
        OptionMap opts(logger, true);
        opts.set(":produce-proofs", true);
        opts.set(":proof-level", std::string("FULL"));
        opts.set(":proof-format", std::string("alethe"));
        HelixSolver hs(opts);
        std::string smt =
            "(set-logic ALL)\n"
            "(declare-sort U 0)\n"
            "(declare-fun x () U) (declare-fun y () U) (declare-fun z () U)\n"
            "(assert (not (distinct x y z)))\n"
            "(assert (not (= x y))) (assert (not (= x z))) (assert (not (= y z)))\n"
            "(check-sat)\n";
        std::ostringstream dummy;
        SMTLIB2Parser parser(hs, opts, dummy);
        chk(parser.parse_string(smt) == 0, "parse 3-arg distinct");
        Term* pf = hs.get_proof();
        std::string err;
        ResoluteStats rst;
        const auto actx = hs.alethe_export_context();
        chk(ProofEngine::check_resolute_proof(hs.theory(), pf, err, &rst, false, &actx.aux_defs),
            ("3-arg distinct Resolute strict check: " + err).c_str());
        AletheStats ast;
        std::string al = AletheProof::export_from_resolute(hs.theory(), pf, &ast, &actx);
        chk(AletheProof::check(al, err, &ast, false) && ast.hole_steps == 0,
            ("3-arg distinct Alethe strict check: " + err).c_str());

        // Bogus non-Boolean @ite proxy equality must be rejected by ResoluteChecker.
        Theory& th = hs.theory();
        Sort* is = th.int_sort();
        Sort* bs = th.bool_sort();
        FunctionSymbol* p_fn = th.get_or_create_fresh_aux_fun("@ite.99", {}, is);
        FunctionSymbol* c_fn = th.declare_fun("cond_it", {}, bs);
        Term* p_t = th.term(p_fn);
        Term* c_t = th.term(c_fn);
        Term* orig_ite = th.mk_ite(c_t, th.constant(Rational::one(), is), th.constant(Rational::zero(), is));
        std::vector<std::pair<Term*, Term*>> defs{{p_t, orig_ite}};
        Sort* p1[1] = {bs};
        FunctionSymbol* f_ax = th.get_or_create_instantiated_fun("axiom", {}, p1, bs, FunctionSymbol::INTERNAL);
        std::vector<Annotation> anns(1);
        anns[0].key = th.intern_string(":ite1");
        anns[0].value = std::monostate{};
        Sort* p3[3] = {bs, bs, bs};
        FunctionSymbol* f_as = th.get_or_create_instantiated_fun("assume", {}, p1, bs, FunctionSymbol::INTERNAL);
        FunctionSymbol* f_rs = th.get_or_create_instantiated_fun("res", {}, p3, bs, FunctionSymbol::INTERNAL);
        Term* eq_bad = th.mk_eq(p_t, th.constant(Rational::value_of(2, 1), is));
        Term* eq_good = th.mk_eq(p_t, th.constant(Rational::one(), is));
        Term* bad_ite = th.term(f_ax, th.annotated_term(anns, th.mk_or(th.term(th.not_fun(), c_t), eq_bad)));
        Term* bad_root = th.term(f_rs, eq_bad,
                                 th.term(f_rs, c_t, th.term(f_as, c_t), bad_ite),
                                 th.term(f_as, th.term(th.not_fun(), eq_bad)));
        chk(!ProofEngine::check_resolute_proof(th, bad_root, err, nullptr, false, &defs),
            "Bogus @ite proxy value must be rejected");
        Term* good_ite = th.term(f_ax, th.annotated_term(anns, th.mk_or(th.term(th.not_fun(), c_t), eq_good)));
        Term* good_root = th.term(f_rs, eq_good,
                                  th.term(f_rs, c_t, th.term(f_as, c_t), good_ite),
                                  th.term(f_as, th.term(th.not_fun(), eq_good)));
        chk(ProofEngine::check_resolute_proof(th, good_root, err, nullptr, false, &defs),
            ("Valid @ite proxy branch must pass: " + err).c_str());
    }

    std::cout << "[PASS] test_root_resolute_dag_rpi_gcd_and_array_strictness\n";
}

static void test_phase1_strict_checker_and_model_prover() {
    auto chk = [](bool cond, const char* msg) {
        if (!cond) {
            std::cerr << "test_phase1_strict_checker_and_model_prover FAILED: " << msg << "\n";
            std::abort();
        }
    };
    Theory th(Logics::value_of("QF_AUFLIA"));
    Sort* bs = th.bool_sort();
    Sort* is = th.int_sort();
    Sort* i_arr[2] = {is, is};
    Sort* arr_s = th.get_sort(smtlib::ARRAY, {}, i_arr);
    Sort* p1[1] = {bs};
    Sort* p3[3] = {bs, bs, bs};
    FunctionSymbol* f_ax = th.get_or_create_instantiated_fun("axiom", {}, p1, bs, FunctionSymbol::INTERNAL);
    FunctionSymbol* f_as = th.get_or_create_instantiated_fun("assume", {}, p1, bs, FunctionSymbol::INTERNAL);
    FunctionSymbol* f_rs = th.get_or_create_instantiated_fun("res", {}, p3, bs, FunctionSymbol::INTERNAL);

    Term* p = th.term(th.declare_fun("p", {}, bs));
    Term* q = th.term(th.declare_fun("q", {}, bs));
    Term* x = th.term(th.declare_fun("x", {}, is));
    Term* y = th.term(th.declare_fun("y", {}, is));
    Term* d = th.term(th.declare_fun("d", {}, is));
    Term* a = th.term(th.declare_fun("a", {}, arr_s));
    Term* b = th.term(th.declare_fun("b", {}, arr_s));
    Term* c_arr = th.term(th.get_function_with_result(smtlib::CONST_SYM, {}, arr_s, std::array<Sort*, 1>{is}), x);
    Term* c_arr2 = th.term(th.get_function_with_result(smtlib::CONST_SYM, {}, arr_s, std::array<Sort*, 1>{is}), y);

    auto mk_ax = [&](std::string_view rule, Term* body) {
        Annotation ann{th.intern_string(rule), std::monostate{}};
        return th.term(f_ax, th.annotated_term({&ann, 1}, body));
    };
    auto reject_unit = [&](std::string_view rule, Term* body, const char* msg) {
        Term* ax = mk_ax(rule, body);
        std::vector<Term*> concl;
        std::string err;
        chk(!ResoluteChecker::check_conclusion(th, ax, concl, err, nullptr, false), msg);
    };

    // 1. Bogus core axioms must be rejected strictly.
    reject_unit(":or+", th.term(th.or_fun(), p, q), "Bogus :or+ of unrelated literals must fail");
    reject_unit(":and-", th.term(th.or_fun(), th.mk_not(th.mk_and(p, p)), q), "Bogus :and- must fail");
    reject_unit(":ite1", th.mk_or(th.mk_not(p), th.mk_eq(th.mk_ite(p, x, y), y)), "Bogus :ite1 wrong branch must fail");
    reject_unit(":del!", th.mk_eq(x, y), "Bogus :del! equating distinct terms must fail");
    reject_unit(":expand", th.mk_eq(x, y), "Bogus :expand without aux_defs must fail");
    reject_unit(":total-int", th.mk_or(th.term("<=", std::array<Term*, 2>{x, y}),
                                        th.term("<=", std::array<Term*, 2>{x, th.term("+", std::array<Term*, 2>{y, th.numeral(1, is)})})),
                "Bogus :total-int non-gap must fail");
    Term* div_xd = th.term("div", std::array<Term*, 2>{x, d});
    Term* mod_xd = th.term("mod", std::array<Term*, 2>{x, d});
    reject_unit(":div-low", th.term("<=", std::array<Term*, 2>{th.term("*", std::array<Term*, 2>{d, div_xd}), x}),
                "Unguarded symbolic :div-low must fail");
    reject_unit(":mod-def", th.mk_eq(x, th.term("+", std::array<Term*, 2>{th.term("*", std::array<Term*, 2>{d, div_xd}), mod_xd})),
                "Unguarded symbolic :mod-def must fail");

    // 2. Bogus multi-literal array axioms must be rejected strictly.
    Term* sel_a = th.term(th.get_select_fun(arr_s), a, x);
    reject_unit(":selectstore1", th.mk_or(th.mk_not(p), th.mk_eq(sel_a, y)),
                "Bogus multi-literal :selectstore1 must fail");
    reject_unit(":const-weakeq", th.mk_or(th.mk_not(th.mk_eq(a, b)), th.mk_eq(x, y)),
                "Bogus :const-weakeq without const arrays must fail");
    // Valid constArrayEq must pass.
    {
        std::vector<Term*> concl;
        std::string err;
        Term* ceq_ax = mk_ax(":const", th.mk_or(th.mk_not(th.mk_eq(c_arr, c_arr2)), th.mk_eq(x, y)));
        chk(ResoluteChecker::check_conclusion(th, ceq_ax, concl, err, nullptr, false),
            ("Valid constArrayEq must pass: " + err).c_str());
    }

    // 3. Reserved symbol shadowing in :define-fun / :refine-fun must be rejected.
    {
        Annotation bad_df{":define-fun", th.intern_string("and")};
        Term* eq_xx = th.mk_eq(x, x);
        Term* pf = th.annotated_term({&bad_df, 1},
                                     th.term(f_rs, eq_xx, mk_ax(":refl", eq_xx), th.term(f_as, th.mk_not(eq_xx))));
        std::string err;
        chk(!ResoluteChecker::check(th, pf, err, nullptr, false),
            "Shadowing built-in `and` via :define-fun must be rejected");
    }

    // 4. Nested ModelProver::simplify_with_proof must produce DAG-verified proof terms,
    //    and tampered RHS / bogus single-step rules must fail check_model_proof.
    {
        Term* xp0 = th.term("+", std::array<Term*, 2>{x, th.numeral(0, is)});
        Term* nested_ite = th.mk_ite(th.true_term(), xp0, y);
        Term* nested_bool = th.mk_not(th.mk_eq(xp0, x));
        Term* same_ite = th.mk_ite(p, xp0, x);
        std::vector<Term*> cases{nested_ite, nested_bool, same_ite, th.mk_eq(xp0, x)};
        for (Term* t : cases) {
            auto r = ModelProver::simplify_with_proof(th, t);
            std::string err;
            chk(ModelProver::check_model_proof(th, {t}, r.eq_proof, err),
                ("ModelProver nested proof must verify: " + err).c_str());
        }
        // Negative: forged single-step :ite1 on nested expression (missing :cong/:trans) must fail!
        std::string err;
        Term* bogus_mp = mk_ax(":ite1", th.mk_eq(nested_ite, y));
        chk(!ModelProver::check_model_proof(th, {nested_ite}, bogus_mp, err),
            "Forged ModelProver :ite1 proof must be rejected");
        // Negative: tampered RHS must fail!
        Term* bad_rhs = mk_ax(":refl", th.mk_eq(nested_ite, y));
        chk(!ModelProver::check_model_proof(th, {nested_ite}, bad_rhs, err),
            "Tampered ModelProver RHS must be rejected");
        // Negative: shadowing built-in in :refine-fun must fail!
        Annotation bad_rf{":refine-fun", th.intern_string("+")};
        auto ok_r = ModelProver::simplify_with_proof(th, nested_ite);
        Term* bad_mp_rf = th.annotated_term({&bad_rf, 1}, ok_r.eq_proof);
        chk(!ModelProver::check_model_proof(th, {nested_ite}, bad_mp_rf, err),
            "Shadowing `+` via :refine-fun in ModelProver must be rejected");
    }

    std::cout << "[PASS] test_phase1_strict_checker_and_model_prover\n";
}

static void test_phase2_proof_tracker_and_provenance() {
    auto chk = [](bool cond, const char* msg) {
        if (!cond) {
            std::cerr << "test_phase2_proof_tracker_and_provenance FAILED: " << msg << "\n";
            std::abort();
        }
    };

    // 1. Disabled ProofTracker must be a pure no-op returning nullptr.
    {
        Theory th(Logics::value_of("QF_UF"));
        ProofTracker pt(th, false);
        Term* x = th.term(th.declare_fun("x", {}, th.bool_sort()));
        chk(!pt.enabled(), "Disabled tracker reports enabled() == false");
        chk(pt.asserted(x) == nullptr, "Disabled asserted() must return nullptr");
        chk(pt.reflexivity(x) == nullptr, "Disabled reflexivity() must return nullptr");
        auto [t, pf] = pt.strip_annotations_with_proof(x);
        chk(t == x && pf == nullptr, "Disabled strip_annotations_with_proof() must return {x, nullptr}");
    }

    // 2. Provenance checking rejects forged `assume` and accepts tracked raw `define-fun`/`let`/`:named`.
    {
        Theory th(Logics::value_of("QF_UF"));
        Sort* bs = th.bool_sort();
        FunctionSymbol* x_fn = th.declare_fun("xp", {}, bs);
        Term* x = th.term(x_fn);
        TermVariable* tv = th.create_term_variable("z", bs);
        TermVariable* tv_arr[1] = {tv};
        Term* fd_body = th.term(th.and_fun(), tv, th.term(th.not_fun(), tv));
        FunctionSymbol* f_def = th.define_fun("fd", tv_arr, bs, fd_body);
        Term* raw = th.term(f_def, x);
        Annotation nm{":named", th.intern_string("a_named")};
        Term* raw_named = th.annotated_term({&nm, 1}, raw);

        ProofTracker pt(th, true);
        auto [t1, pf1] = pt.expand_defs_with_proof(raw);
        auto [t2, pf2] = pt.strip_annotations_with_proof(t1);
        Term* eq_pf = (pf1 && raw != t1) ? pf1 : nullptr;
        if (pf2 && t1 != t2) eq_pf = eq_pf ? pt.transitivity(raw, t1, t2, eq_pf, pf2) : pf2;
        Term* a_pf = pt.asserted(raw_named);
        Term* body_pf = (eq_pf && raw != t2) ? pt.modus_ponens(a_pf, raw, t2, eq_pf) : a_pf;
        // t2 is (and x (not x)) -> derive false via :and- + :res
        Term* p_x = pt.resolve(t2, body_pf, pt.axiom(ResoluteRule::AND_MINUS, std::array<Term*, 2>{th.term(th.not_fun(), t2), x}));
        Term* p_nx = pt.resolve(t2, body_pf, pt.axiom(ResoluteRule::AND_MINUS, std::array<Term*, 2>{th.term(th.not_fun(), t2), th.term(th.not_fun(), x)}));
        Term* root = pt.resolve(x, p_x, p_nx);

        std::vector<Term*> asserted{raw_named};
        std::string err;
        chk(ResoluteChecker::check(th, root, err, nullptr, false, nullptr, &asserted),
            ("Tracked define-fun proof must pass provenance check: " + err).c_str());

        // Forged assumption not in `asserted` must be rejected.
        std::vector<Term*> wrong_asserted{x};
        chk(!ResoluteChecker::check(th, root, err, nullptr, false, nullptr, &wrong_asserted),
            "Forged `assume` not in asserted_terms must be rejected");
    }

    // 3. End-to-end check-sat-assuming with lifted (ite ...) must pass provenance check.
    {
        DefaultLogger log;
        OptionMap opts(log, true);
        opts.set(":produce-proofs", true);
        opts.set(":proof-level", std::string("FULL"));
        opts.set(":proof-check-mode", true);
        HelixSolver hs(opts);
        std::string smt =
            "(set-logic ALL)\n"
            "(declare-fun b () Bool)\n"
            "(declare-datatypes ((D 0)) (((c (s Int)))))\n"
            "(check-sat-assuming ((not (= (c (ite b 1 0)) (ite b (c 1) (c 0))))))\n";
        std::ostringstream out;
        SMTLIB2Parser parser(hs, opts, out);
        chk(parser.parse_string(smt) == 0, "parse bug310-like assumption");
        chk(out.str().find("unsat") != std::string::npos, "expected unsat");
        Term* pf = hs.get_proof();
        const auto actx = hs.alethe_export_context();
        std::vector<Term*> allowed = actx.assertions;
        allowed.insert(allowed.end(), actx.assumptions.begin(), actx.assumptions.end());
        std::string err;
        chk(ProofEngine::check_resolute_proof(hs.theory(), pf, err, nullptr, true, &actx.aux_defs, &allowed),
            ("check-sat-assuming provenance must pass: " + err).c_str());
    }

    std::cout << "[PASS] test_phase2_proof_tracker_and_provenance\n";
}

static void test_phase3_proof_simplifier_lowering() {
    auto chk = [](bool ok, const char* msg) {
        if (!ok) {
            std::cerr << "FAIL [test_phase3_proof_simplifier_lowering]: " << msg << "\n";
            std::exit(1);
        }
    };
    Theory th(Logics::value_of("QF_UFLIRA"));
    Sort* is = th.int_sort();
    Sort* rs = th.real_sort();
    Sort* bs = th.bool_sort();
    Sort* p1[1] = {bs};
    Sort* p3[3] = {bs, bs, bs};
    FunctionSymbol* assume_fn = th.get_or_create_instantiated_fun("assume", {}, p1, bs, FunctionSymbol::INTERNAL);
    FunctionSymbol* axiom_fn = th.get_or_create_instantiated_fun("axiom", {}, p1, bs, FunctionSymbol::INTERNAL);
    FunctionSymbol* res_fn = th.get_or_create_instantiated_fun("res", {}, p3, bs, FunctionSymbol::INTERNAL);
    Sort* i1[1] = {is};
    Sort* i2[2] = {is, is};
    Sort* r2[2] = {rs, rs};
    FunctionSymbol* f_fn = th.declare_fun("f", i1, is);
    FunctionSymbol* plus_i = th.get_function(smtlib::PLUS, i2);
    FunctionSymbol* minus_i = th.get_function(smtlib::MINUS, i2);
    FunctionSymbol* mul_r = th.get_function(smtlib::MUL, r2);
    FunctionSymbol* plus_r = th.get_function(smtlib::PLUS, r2);
    Term* a = th.term(th.declare_fun("a", {}, is));
    Term* b = th.term(th.declare_fun("b", {}, is));
    Term* x = th.term(th.declare_fun("x", {}, is));
    Term* y = th.term(th.declare_fun("y", {}, is));
    Term* xr = th.term(th.declare_fun("xr", {}, rs));
    Term* yr = th.term(th.declare_fun("yr", {}, rs));
    Term* c0 = th.numeral(BigInt(0));
    Term* c1 = th.numeral(BigInt(1));
    Term* c2 = th.numeral(BigInt(2));
    Term* c4 = th.numeral(BigInt(4));
    Term* c6 = th.numeral(BigInt(6));
    auto mk_eq_raw = [&](Term* u, Term* v) {
        return th.term(th.get_equals_fun(u->sort()->real_sort()), u, v);
    };
    auto check_strict_refutation = [&](Term* pf, const char* label) {
        std::string err;
        chk(pf != nullptr, label);
        Term* simp = ProofSimplifier::simplify(th, pf);
        chk(ProofEngine::check_resolute_proof(th, simp, err, nullptr, false),
            (std::string(label) + " resolute: " + err).c_str());
        AletheStats astats;
        std::string al = AletheProof::export_from_resolute(th, simp, &astats);
        chk(AletheProof::check(al, err, &astats, false),
            (std::string(label) + " alethe: " + err).c_str());
        chk(astats.hole_steps == 0, (std::string(label) + " unexpected Alethe hole").c_str());
    };

    // 1. CC lemma with numeric constant contradiction: a=0, f(a)=f(b), b=1 => false.
    {
        Term* eq_a0 = mk_eq_raw(a, c0);
        Term* eq_b1 = mk_eq_raw(b, c1);
        Term* eq_01 = mk_eq_raw(c0, c1);
        std::vector<Term*> cl{
            th.term(th.not_fun(), eq_a0),
            th.term(th.not_fun(), eq_b1),
            th.term(th.not_fun(), eq_01),
        };
        Term* pf = ProofSimplifier::elaborate_cc_lemma_terms(th, cl, axiom_fn, res_fn);
        chk(pf != nullptr, "cc numeric constant contra returns proof");
        Term* eq_fa_fb = mk_eq_raw(th.term(f_fn, a), th.term(f_fn, b));
        Term* eq_fa_0 = mk_eq_raw(th.term(f_fn, a), c0);
        Term* eq_fb_1 = mk_eq_raw(th.term(f_fn, b), c1);
        std::vector<Term*> cl2{
            th.term(th.not_fun(), eq_a0),
            th.term(th.not_fun(), eq_b1),
            th.term(th.not_fun(), eq_fa_fb),
            th.term(th.not_fun(), eq_fa_0),
            th.term(th.not_fun(), eq_fb_1),
        };
        // Wrap as coarse :cong leaf inside a refutation to also test simplify() pre-pass.
        Term* big_or = th.term(th.or_fun(), cl2);
        Annotation ann;
        ann.key = th.intern_string(":cong");
        ann.value = std::monostate{};
        Term* leaf = th.term(axiom_fn, th.annotated_term({&ann, 1}, big_or));
        Term* ref = th.term(res_fn, eq_a0, th.term(assume_fn, eq_a0), leaf);
        ref = th.term(res_fn, eq_b1, th.term(assume_fn, eq_b1), ref);
        ref = th.term(res_fn, eq_fa_fb, th.term(assume_fn, eq_fa_fb), ref);
        ref = th.term(res_fn, eq_fa_0, th.term(assume_fn, eq_fa_0), ref);
        ref = th.term(res_fn, eq_fb_1, th.term(assume_fn, eq_fb_1), ref);
        check_strict_refutation(ref, "cc-const-contra");
        (void)pf;
    }

    // 2. 1-literal affine zero equality: (= (+ x y) (+ y x)).
    {
        Term* xy = th.term(plus_i, x, y);
        Term* yx = th.term(plus_i, y, x);
        Term* eq_xy_yx = mk_eq_raw(xy, yx);
        Term* pf = ProofSimplifier::elaborate_la_eq_lemma(th, {eq_xy_yx}, axiom_fn, res_fn);
        chk(pf != nullptr, "1-lit affine zero eq returns proof");
        Term* ref = th.term(res_fn, eq_xy_yx, pf, th.term(assume_fn, th.term(th.not_fun(), eq_xy_yx)));
        check_strict_refutation(ref, "la-eq-zero");
    }

    // 3. 2-literal scaled affine equality equivalence (including negative & fractional scale).
    {
        Term* lhs = th.term(minus_i, th.term(minus_i, x, c2), y);
        Term* p1_eq = mk_eq_raw(lhs, c4);
        Term* n1_eq = mk_eq_raw(x, th.term(plus_i, c6, y));
        Term* pf = ProofSimplifier::elaborate_la_eq_lemma(
            th, {p1_eq, th.term(th.not_fun(), n1_eq)}, axiom_fn, res_fn);
        chk(pf != nullptr, "2-lit affine eq pair returns proof");
        Term* ref = th.term(res_fn, p1_eq, pf, th.term(assume_fn, th.term(th.not_fun(), p1_eq)));
        ref = th.term(res_fn, n1_eq, th.term(assume_fn, n1_eq), ref);
        check_strict_refutation(ref, "la-eq-pair-int");

        // Fractional negative scaling on Real: 2*xr + 3*yr = 6  <=>  -2/3*xr - yr = -2
        Term* r_two = th.constant(Rational::value_of(2), rs);
        Term* r_three = th.constant(Rational::value_of(3), rs);
        Term* r_six = th.constant(Rational::value_of(6), rs);
        Term* r_neg_two = th.constant(Rational::value_of(-2), rs);
        Term* r_neg_twothirds = th.constant(Rational::value_of(-2, 3), rs);
        Term* r_neg_one = th.constant(Rational::value_of(-1), rs);
        Term* rl = th.term(plus_r, th.term(mul_r, r_two, xr), th.term(mul_r, r_three, yr));
        Term* rn = th.term(plus_r, th.term(mul_r, r_neg_twothirds, xr), th.term(mul_r, r_neg_one, yr));
        Term* pr = mk_eq_raw(rl, r_six);
        Term* nr = mk_eq_raw(r_neg_two, rn); // flipped orientation!
        Term* pfr = ProofSimplifier::elaborate_la_eq_lemma(
            th, {pr, th.term(th.not_fun(), nr)}, axiom_fn, res_fn);
        chk(pfr != nullptr, "2-lit fractional negative real eq pair returns proof");
        Term* refr = th.term(res_fn, pr, pfr, th.term(assume_fn, th.term(th.not_fun(), pr)));
        refr = th.term(res_fn, nr, th.term(assume_fn, nr), refr);
        check_strict_refutation(refr, "la-eq-pair-real-frac");
    }

    // 4. 3-literal affine transitivity (with flipped premise orientations).
    {
        Term* xy = th.term(plus_i, x, y);
        Term* yx = th.term(plus_i, y, x);
        Term* eq_ab = mk_eq_raw(a, b);
        Term* eq_xy_a = mk_eq_raw(xy, a); // flipped vs (a = xy)
        Term* eq_b_yx = mk_eq_raw(b, yx); // flipped vs (yx = b)
        std::vector<Term*> cl{eq_ab, th.term(th.not_fun(), eq_xy_a), th.term(th.not_fun(), eq_b_yx)};
        Term* pf = ProofSimplifier::elaborate_la_eq_lemma(th, cl, axiom_fn, res_fn);
        chk(pf != nullptr, "3-lit affine trans3 returns proof");
        Term* ref = th.term(res_fn, eq_ab, pf, th.term(assume_fn, th.term(th.not_fun(), eq_ab)));
        ref = th.term(res_fn, eq_xy_a, th.term(assume_fn, eq_xy_a), ref);
        ref = th.term(res_fn, eq_b_yx, th.term(assume_fn, eq_b_yx), ref);
        check_strict_refutation(ref, "la-trans3");
    }

    std::cout << "[PASS] test_phase3_proof_simplifier_lowering\n";
}

static void test_native_resolute_quant_and_preproc() {
    auto chk = [](bool cond, const char* msg) {
        if (!cond) {
            std::cerr << "test_native_resolute_quant_and_preproc FAILED: " << msg << "\n";
            std::abort();
        }
    };

    // 1. ProofTracker::quant_cong for annotations, define-fun, and alpha-renamed let + negative tests.
    {
        Theory th(Logics::value_of("ALL"));
        ProofTracker pt(th, true);
        Sort* is = th.int_sort();
        Sort* rs = th.real_sort();
        Sort* bs = th.bool_sort();
        TermVariable* xv = th.create_term_variable("x", is);
        Term* z = th.numeral(0, is);
        Annotation qid{":qid", th.intern_string("q1")};
        Term* ann_body = th.annotated_term({&qid, 1}, th.mk_eq(xv, z));
        Term* q_ann = th.quantified_formula(QuantifiedFormula::FORALL, std::array<TermVariable*, 1>{xv}, ann_body);
        auto [q_stripped, pf_strip] = pt.strip_annotations_with_proof(q_ann);
        std::vector<Term*> concl;
        std::string err;
        chk(q_stripped != q_ann && pf_strip != nullptr, "strip_annotations_with_proof must rewrite inside forall");
        chk(ResoluteChecker::check_conclusion(th, pf_strip, concl, err, nullptr, false),
            ("quant_cong strip_annotations must pass strictly: " + err).c_str());
        chk(concl.size() == 1, "quant_cong concludes unit equality");

        // Negative: quant node whose body_eq_pf depends on `assume` must be rejected!
        Sort* p1[1] = {bs};
        Sort* p3[3] = {bs, bs, bs};
        FunctionSymbol* f_as = th.get_or_create_instantiated_fun("assume", {}, p1, bs, FunctionSymbol::INTERNAL);
        FunctionSymbol* f_q = th.get_or_create_instantiated_fun("quant", {}, p3, bs, FunctionSymbol::INTERNAL);
        Term* eq_xz = th.mk_eq(xv, z);
        Term* bad_q = th.term(f_q, q_ann, q_stripped, th.term(f_as, th.mk_eq(ann_body, th.mk_eq(xv, z))));
        chk(!ResoluteChecker::check_conclusion(th, bad_q, concl, err, nullptr, false),
            "quant node depending on assume must be rejected");
        // Negative: mismatched body equality must be rejected!
        Term* bad_eq_q = th.term(f_q, q_ann, q_stripped, pt.reflexivity(eq_xz));
        chk(!ResoluteChecker::check_conclusion(th, bad_eq_q, concl, err, nullptr, false),
            "quant node with mismatched body equality must be rejected");

        // Shadowed let inside quantifier (`issue11066` pattern).
        TermVariable* xr = th.create_term_variable("xr", rs);
        TermVariable* yr = th.create_term_variable("yr", rs);
        Term* inner_q = th.quantified_formula(QuantifiedFormula::EXISTS, std::array<TermVariable*, 1>{xr},
                                              th.term(">", std::array<Term*, 2>{th.constant(Rational::zero(), rs), yr}));
        Term* let_b = th.let(std::array<TermVariable*, 1>{yr}, std::array<Term*, 1>{xr},
                             th.mk_and(th.term("<=", std::array<Term*, 2>{th.constant(Rational::zero(), rs), xr}), inner_q));
        Term* q_let = th.quantified_formula(QuantifiedFormula::EXISTS, std::array<TermVariable*, 1>{xr}, let_b);
        auto [q_unlet, pf_unlet] = pt.unlet_with_proof(q_let);
        chk(q_unlet != q_let && pf_unlet != nullptr, "unlet_with_proof must rewrite inside exists");
        chk(ResoluteChecker::check_conclusion(th, pf_unlet, concl, err, nullptr, false),
            ("quant_cong unlet must pass strictly: " + err).c_str());

        // define-fun inside quantifier (`dd_issue3481` / `dd_N627` pattern).
        FunctionSymbol* df = th.define_fun("d", std::array<TermVariable*, 1>{xv}, bs, th.mk_eq(xv, z));
        Term* q_df = th.quantified_formula(QuantifiedFormula::EXISTS, std::array<TermVariable*, 1>{xv}, th.term(df, xv));
        auto [q_exp, pf_exp] = pt.expand_defs_with_proof(q_df);
        chk(q_exp != q_df && pf_exp != nullptr, "expand_defs_with_proof must rewrite inside exists");
        chk(ResoluteChecker::check_conclusion(th, pf_exp, concl, err, nullptr, false),
            ("quant_cong expand_defs must pass strictly: " + err).c_str());

        // DT match lowering (`dt-color-2.6` pattern).
        SortSymbol* color_ss = th.declare_datatype_symbol("Color", 0);
        Sort* color_s = th.get_sort(color_ss, {}, {});
        DataTypeConstructor c_red; c_red.name = th.intern_string("red");
        DataTypeConstructor c_green; c_green.name = th.intern_string("green");
        th.register_datatype_constructors(color_ss, {}, {c_red, c_green});
        FunctionSymbol* fn_red = th.instantiate_dt_constructor(color_ss, 0, {});
        FunctionSymbol* fn_green = th.instantiate_dt_constructor(color_ss, 1, {});
        Term* c = th.term(th.declare_fun("c", {}, color_s));
        MatchTerm::Case c1{fn_red, {}, th.numeral(5, is)};
        MatchTerm::Case c2{fn_green, {}, th.numeral(3, is)};
        Term* m_term = th.match(c, std::array<MatchTerm::Case, 2>{c1, c2});
        Term* m_formula = th.term("<", std::array<Term*, 2>{m_term, z});
        auto [m_low, pf_m] = pt.lower_match_with_proof(m_formula);
        chk(m_low != m_formula && pf_m != nullptr, "lower_match_with_proof must rewrite match term");
        chk(ResoluteChecker::check_conclusion(th, pf_m, concl, err, nullptr, false),
            ("lower_match_with_proof must pass strictly: " + err).c_str());
    }

    // 2. End-to-end native Resolute checks with ZERO oracles (`allow_oracle = false`).
    auto check_zero_oracle_unsat = [&](const char* name, const std::string& smt) {
        DefaultLogger logger;
        OptionMap opts(logger, true);
        opts.set(":produce-proofs", true);
        opts.set(":proof-check-mode", true);
        opts.set(":proof-level", std::string("FULL"));
        HelixSolver solver(opts);
        SMTLIB2Parser parser(solver, opts, std::cerr);
        std::istringstream iss(smt);
        chk(parser.parse_stream(iss) == 0, name);
        Term* pf = solver.get_proof();
        chk(pf != nullptr, name);
        std::string err;
        ResoluteStats stats;
        const auto actx = solver.alethe_export_context();
        std::vector<Term*> allowed = actx.assertions;
        allowed.insert(allowed.end(), actx.assumptions.begin(), actx.assumptions.end());
        chk(ResoluteChecker::check(solver.theory(), pf, err, &stats, false, &actx.aux_defs, &allowed),
            (std::string(name) + ": " + err).c_str());
        chk(stats.oracle_steps == 0, (std::string(name) + ": expected 0 oracle steps").c_str());
    };

    check_zero_oracle_unsat(
        "native-forall-minus-inst",
        "(set-logic UFLIA)\n"
        "(declare-fun p (Int) Bool)\n"
        "(declare-fun a () Int)\n"
        "(assert (forall ((x Int)) (p x)))\n"
        "(assert (not (p a)))\n"
        "(check-sat)\n");

    check_zero_oracle_unsat(
        "native-exists-plus-inst",
        "(set-logic UFLIA)\n"
        "(declare-fun p (Int) Bool)\n"
        "(declare-fun a () Int)\n"
        "(assert (not (exists ((x Int)) (not (p x)))))\n"
        "(assert (not (p a)))\n"
        "(check-sat)\n");

    check_zero_oracle_unsat(
        "native-exists-minus-skolem",
        "(set-logic UFLIA)\n"
        "(declare-fun p (Int) Bool)\n"
        "(assert (exists ((x Int)) (and (p x) (not (p x)))))\n"
        "(check-sat)\n");

    check_zero_oracle_unsat(
        "native-forall-plus-skolem",
        "(set-logic UFLIA)\n"
        "(declare-fun p (Int) Bool)\n"
        "(assert (not (forall ((x Int)) (or (p x) (not (p x))))))\n"
        "(check-sat)\n");

    check_zero_oracle_unsat(
        "native-chained-ineq-and-divisible",
        "(set-logic QF_LIA)\n"
        "(declare-fun a () Int)\n"
        "(declare-fun b () Int)\n"
        "(declare-fun c () Int)\n"
        "(assert (< a b c))\n"
        "(assert (>= a c))\n"
        "(check-sat)\n");

    check_zero_oracle_unsat(
        "native-divisible-bridge",
        "(set-logic QF_LIA)\n"
        "(declare-fun x () Int)\n"
        "(assert ((_ divisible 14) x))\n"
        "(assert (not ((_ divisible 7) x)))\n"
        "(check-sat)\n");

    check_zero_oracle_unsat(
        "native-nested-div",
        "(set-logic QF_LIA)\n"
        "(declare-fun a () Int)\n"
        "(assert (>= a 0))\n"
        "(assert (< (div a 2) (div (div a 2) 2)))\n"
        "(check-sat)\n");

    check_zero_oracle_unsat(
        "native-const-div-mod-nested",
        "(set-logic QF_LIA)\n"
        "(assert (= 0 (mod (div (- 6) 2) 2)))\n"
        "(check-sat)\n");

    check_zero_oracle_unsat(
        "native-vacuous-exists-inside-and",
        "(set-logic UFLIA)\n"
        "(declare-fun x () Int)\n"
        "(assert (and (= x 0) (exists ((y Int)) (> x 1))))\n"
        "(check-sat)\n");

    check_zero_oracle_unsat(
        "native-assumption-preproc-bridged",
        "(set-logic QF_LIA)\n"
        "(declare-fun p () Bool)\n"
        "(declare-fun x () Int)\n"
        "(define-fun f ((a Int)) Bool (< a 0))\n"
        "(check-sat-assuming ((and p false)))\n");

    check_zero_oracle_unsat(
        "native-assumption-let-and-ineq",
        "(set-logic QF_LIA)\n"
        "(declare-fun x () Int)\n"
        "(assert (>= x 0))\n"
        "(check-sat-assuming ((let ((z x)) (< z 0))))\n");

    check_zero_oracle_unsat(
        "native-assumption-define-fun-and-eq",
        "(set-logic QF_LIA)\n"
        "(declare-fun x () Int)\n"
        "(define-fun negx ((a Int)) Bool (= a (- 1)))\n"
        "(assert (= x 1))\n"
        "(check-sat-assuming ((negx x)))\n");

    std::cout << "[PASS] test_native_resolute_quant_and_preproc\n";
}

void test_scaled_trichotomy_and_strict_farkas() {
    auto chk = [](bool cond, const char* msg) {
        if (!cond) {
            std::cerr << "FAIL: " << msg << "\n";
            std::exit(1);
        }
    };
    Theory th(Logics::value_of("QF_LIA"));
    Sort* ints = th.int_sort();
    Sort* ps[2] = {ints, ints};
    Sort* bs = th.bool_sort();
    Sort* ax_p[1] = {bs};
    FunctionSymbol* f_ax = th.get_or_create_instantiated_fun("axiom", {}, ax_p, bs, FunctionSymbol::INTERNAL);
    FunctionSymbol* le_f = th.get_function(smtlib::LEQ, ps);
    FunctionSymbol* sub_f = th.get_function(smtlib::MINUS, ps);
    FunctionSymbol* mul_f = th.get_function(smtlib::MUL, ps);
    FunctionSymbol* add_f = th.get_function(smtlib::PLUS, ps);
    Term* x = th.term(th.declare_fun("x", {}, ints));
    Term* y = th.term(th.declare_fun("y", {}, ints));
    Term* c1 = th.constant(Rational::value_of(1), ints);
    Term* c2 = th.constant(Rational::value_of(2), ints);
    Term* c3 = th.constant(Rational::value_of(3), ints);
    Term* c6 = th.constant(Rational::value_of(6), ints);
    Term* eq = th.mk_eq(th.term(mul_f, c3, x), th.term(add_f, th.term(mul_f, c3, y), c6));
    Term* diff = th.term(sub_f, x, y);
    Term* nle2 = th.term(th.not_fun(), th.term(le_f, diff, c2));
    Term* le1 = th.term(le_f, diff, c1);
    Term* nle3 = th.term(th.not_fun(), th.term(le_f, diff, c3));

    auto mk_ax = [&](const std::string& rule, const std::string& val, Term* body) -> Term* {
        std::vector<Annotation> anns(1);
        anns[0].key = th.intern_string(rule);
        if (!val.empty()) anns[0].value = th.intern_string(val);
        else anns[0].value = std::monostate{};
        return th.term(f_ax, th.annotated_term(anns, body));
    };

    Sort* p3[3] = {bs, bs, bs};
    FunctionSymbol* f_ass = th.get_or_create_instantiated_fun("assume", {}, ax_p, bs, FunctionSymbol::INTERNAL);
    FunctionSymbol* f_res = th.get_or_create_instantiated_fun("res", {}, p3, bs, FunctionSymbol::INTERNAL);
    std::string err;
    Term* good_tri = mk_ax(":trichotomy", "", th.term(th.or_fun(), eq, nle2, le1));
    Term* a_eq = th.term(f_ass, th.term(th.not_fun(), eq));
    Term* a_le2 = th.term(f_ass, th.term(le_f, diff, c2));
    Term* a_nle1 = th.term(f_ass, th.term(th.not_fun(), le1));
    Term* r1 = th.term(f_res, eq, good_tri, a_eq);
    Term* r2 = th.term(f_res, th.term(le_f, diff, c2), a_le2, r1);
    Term* r3 = th.term(f_res, le1, r2, a_nle1);
    chk(ProofEngine::check_resolute_proof(th, r3, err, nullptr, false),
        ("Scaled Int :trichotomy must pass: " + err).c_str());

    AletheStats ast;
    std::string al_txt = AletheProof::export_from_resolute(th, r3, &ast);
    chk(ast.hole_steps == 0, ("Scaled Int :trichotomy must export with 0 Alethe holes, got " +
                              std::to_string(ast.hole_steps) + "\n" + al_txt).c_str());
    chk(AletheProof::check(al_txt, err, &ast, false),
        ("Scaled Int :trichotomy Alethe proof must check cleanly: " + err).c_str());

    err.clear();
    Term* bad_tri = mk_ax(":trichotomy", "", th.term(th.or_fun(), eq, nle3, le1));
    chk(!ProofEngine::check_resolute_proof(th, bad_tri, err, nullptr, false) &&
            err.find(":trichotomy") != std::string::npos,
        ("Invalid scaled Int :trichotomy must be rejected by :trichotomy rule, got: " + err).c_str());

    err.clear();
    Term* bad_fk = mk_ax(":farkas", "1,1", th.term(th.or_fun(), eq, nle2, le1));
    chk(!ProofEngine::check_resolute_proof(th, bad_fk, err, nullptr, false) &&
            err.find("multiplier count") != std::string::npos,
        ("Mismatched :farkas multiplier count must be rejected, got: " + err).c_str());

    // BoundProp / EqProp end-to-end check (zero-oracle Resolute + Alethe).
    {
        DefaultLogger logger;
        OptionMap opts(logger, true);
        opts.set(":print-success", false);
        opts.set(":produce-proofs", true);
        opts.set(":proof-level", std::string("FULL"));
        HelixSolver solver(opts);
        std::ostringstream out;
        SMTLIB2Parser parser(solver, opts, out);
        chk(parser.parse_string(
                "(set-logic QF_LIA)\n"
                "(declare-fun x () Int)\n"
                "(assert (>= x 5))\n"
                "(assert (<= x 5))\n"
                "(assert (not (= x 5)))\n"
                "(check-sat)\n") == 0, "parse BoundProp/EqProp test");
        Term* pf = solver.get_proof();
        ResoluteStats rs;
        const auto actx = solver.alethe_export_context();
        std::string rerr;
        chk(ProofEngine::check_resolute_proof(
                solver.theory(), pf, rerr, &rs, false, &actx.aux_defs, &actx.assertions),
            ("BoundProp/EqProp Resolute must pass with 0 oracles: " + rerr).c_str());
        chk(rs.oracle_steps == 0, "BoundProp/EqProp must have 0 oracle steps");
    }

    std::cout << "[PASS] test_scaled_trichotomy_and_strict_farkas\n";
}

void test_java_smtinterpol_parity_and_strictness() {
    auto chk = [](bool cond, const char* msg) {
        if (!cond) {
            std::cerr << "FAIL: " << msg << "\n";
            std::exit(1);
        }
    };
    auto check_zero_oracle = [&](const char* name, const char* smt) {
        DefaultLogger logger;
        OptionMap opts(logger, true);
        opts.set(":print-success", false);
        opts.set(":produce-proofs", true);
        opts.set(":proof-level", std::string("FULL"));
        HelixSolver solver(opts);
        std::ostringstream out;
        SMTLIB2Parser parser(solver, opts, out);
        chk(parser.parse_string(smt) == 0, name);
        Term* pf = solver.get_proof();
        ResoluteStats rs;
        const auto actx = solver.alethe_export_context();
        std::vector<Term*> allowed = actx.assertions;
        allowed.insert(allowed.end(), actx.assumptions.begin(), actx.assumptions.end());
        std::string err;
        chk(ProofEngine::check_resolute_proof(
                solver.theory(), pf, err, &rs, false, &actx.aux_defs, &allowed),
            (std::string(name) + " failed Resolute check: " + err).c_str());
        chk(rs.oracle_steps == 0, (std::string(name) + " had oracle steps").c_str());
    };

    check_zero_oracle(
        "parity-mod-neg-divisor",
        "(set-logic QF_LIA)\n"
        "(declare-fun x () Int)\n"
        "(assert (not (= (mod x 101) (mod x (- 101)))))\n"
        "(check-sat)\n");

    check_zero_oracle(
        "parity-poly-mul-assumption",
        "(set-logic ALL)\n"
        "(declare-fun x () Real)\n"
        "(declare-fun y () Real)\n"
        "(check-sat-assuming ((not (= (* x y) (* y x)))))\n");

    check_zero_oracle(
        "parity-horn-non-bv-quant",
        "(set-logic HORN)\n"
        "(declare-fun a () Real)\n"
        "(assert (= a 0.0))\n"
        "(assert (forall ((q3 Real) (q4 Bool)) (distinct (- q3 (+ q3 q3)) (+ q3 q3) q3)))\n"
        "(check-sat)\n");

    check_zero_oracle(
        "parity-gomory-lia-unsat",
        "(set-logic QF_LIA)\n"
        "(declare-fun x () Int)\n"
        "(declare-fun y () Int)\n"
        "(assert (<= (+ (* 3 x) (* 2 y)) 4))\n"
        "(assert (<= 3 (+ (* 3 x) (* 2 y))))\n"
        "(assert (<= (- (* 3 x) (* 2 y)) 2))\n"
        "(assert (<= 1 (- (* 3 x) (* 2 y))))\n"
        "(check-sat)\n");

    // Negative strictness checks matching Java SMTInterpol MinimalProofChecker.
    Theory th(Logics::value_of("QF_UFLIA"));
    Sort* ints = th.int_sort();
    Sort* bs = th.bool_sort();
    Sort* p1[1] = {bs};
    Sort* ps2[2] = {ints, ints};
    Sort* u1[1] = {ints};
    FunctionSymbol* f_ax = th.get_or_create_instantiated_fun("axiom", {}, p1, bs, FunctionSymbol::INTERNAL);
    FunctionSymbol* pred_p = th.declare_fun("P", u1, bs);
    FunctionSymbol* le_f = th.get_function(smtlib::LEQ, ps2);
    FunctionSymbol* mod_f = th.get_function(smtlib::MOD, ps2);
    FunctionSymbol* div_f = th.get_function(smtlib::DIV, ps2);
    Term* a = th.term(th.declare_fun("a", {}, ints));
    Term* b = th.term(th.declare_fun("b", {}, ints));
    Term* c = th.term(th.declare_fun("c", {}, bs));
    Term* z0 = th.constant(Rational::zero(), ints);
    Term* c2 = th.constant(Rational::value_of(2), ints);
    auto mk_ax = [&](std::string_view rule, Term* body) -> Term* {
        std::vector<Annotation> anns(1);
        anns[0].key = th.intern_string(rule);
        anns[0].value = std::monostate{};
        return th.term(f_ax, th.annotated_term(anns, body));
    };

    std::string err;
    Term* l1 = th.term(le_f, a, z0);
    Term* l2 = th.term(le_f, b, z0);
    Term* l3 = th.term(le_f, z0, a);
    Term* bad_bare_farkas = mk_ax(":farkas", th.term(th.or_fun(), l1, l2, l3));
    chk(!ProofEngine::check_resolute_proof(th, bad_bare_farkas, err, nullptr, false) &&
            err.find("missing explicit multipliers") != std::string::npos,
        ("Bare 3-lit :farkas must be rejected, got: " + err).c_str());

    err.clear();
    Term* bad_cong_pred = mk_ax(":cong", th.term(th.or_fun(), th.term(pred_p, a), th.term(th.not_fun(), th.mk_eq(a, b))));
    chk(!ProofEngine::check_resolute_proof(th, bad_cong_pred, err, nullptr, false),
        "Bogus predicate :cong must be rejected");

    err.clear();
    Term* ite_ab = th.term(th.get_ite_fun(ints), c, a, b);
    Term* bad_cong_ite = mk_ax(":cong", th.term(th.or_fun(), th.mk_eq(ite_ab, b), th.term(th.not_fun(), th.mk_eq(a, b))));
    chk(!ProofEngine::check_resolute_proof(th, bad_cong_ite, err, nullptr, false),
        "Bogus ITE :cong must be rejected");

    err.clear();
    Term* mod0 = th.term(mod_f, a, z0);
    Term* bad_mod0 = mk_ax(":mod-def", th.term(le_f, z0, mod0));
    chk(!ProofEngine::check_resolute_proof(th, bad_mod0, err, nullptr, false),
        "Unguarded 0 <= (mod a 0) must be rejected by :mod-def");

    err.clear();
    Term* bad_polymul = mk_ax(":poly*", th.mk_eq(th.term(div_f, a, c2), th.term(div_f, b, c2)));
    chk(!ProofEngine::check_resolute_proof(th, bad_polymul, err, nullptr, false),
        "Non-polynomial :poly* must be rejected");

    std::cout << "[PASS] test_java_smtinterpol_parity_and_strictness\n";
}

static void test_smtlib_probe_regressions() {
    auto chk = [](bool cond, const char* msg) {
        if (!cond) {
            std::cerr << "test_smtlib_probe_regressions FAILED: " << msg << "\n";
            std::abort();
        }
    };

    // 1. ProofTracker::congruence with duplicate changed arguments: (f a a) -> (f b b).
    {
        Theory th(Logics::value_of("QF_UF"));
        ProofTracker pt(th, true);
        Sort* us = th.get_sort(th.declare_sort("U", 0), {}, {});
        Sort* p2[2] = {us, us};
        FunctionSymbol* f = th.declare_fun("f", p2, us);
        Term* a = th.term(th.declare_fun("a", {}, us));
        Term* b = th.term(th.declare_fun("b", {}, us));
        Term* faa = th.term(f, a, a);
        Term* fbb = th.term(f, b, b);
        Term* eq_ab = th.mk_eq(a, b);
        Term* eq_pf = pt.asserted(eq_ab);
        Term* cong_pf = pt.congruence(faa, fbb, std::array<Term*, 2>{a, a}, std::array<Term*, 2>{b, b},
                                      std::array<Term*, 2>{eq_pf, eq_pf});
        std::vector<Term*> concl;
        std::string err;
        chk(cong_pf != nullptr, "congruence with duplicate changed args must succeed");
        chk(ResoluteChecker::check_conclusion(th, cong_pf, concl, err, nullptr, false),
            ("duplicate-arg congruence failed strict check: " + err).c_str());
        chk(concl.size() == 1 && concl[0] == th.mk_eq(faa, fbb),
            "duplicate-arg congruence must conclude (= (f a a) (f b b))");
    }

    auto check_zero_oracle = [&](const char* name, const std::string& smt) {
        DefaultLogger logger;
        OptionMap opts(logger, true);
        opts.set(":print-success", false);
        opts.set(":produce-proofs", true);
        opts.set(":proof-level", std::string("FULL"));
        HelixSolver solver(opts);
        std::ostringstream out;
        SMTLIB2Parser parser(solver, opts, out);
        chk(parser.parse_string(smt) == 0, name);
        Term* pf = solver.get_proof();
        chk(pf != nullptr, name);
        ResoluteStats rs;
        const auto actx = solver.alethe_export_context();
        std::vector<Term*> allowed = actx.assertions;
        allowed.insert(allowed.end(), actx.assumptions.begin(), actx.assumptions.end());
        std::string err;
        chk(ProofEngine::check_resolute_proof(
                solver.theory(), pf, err, &rs, false, &actx.aux_defs, &allowed),
            (std::string(name) + " failed Resolute check: " + err).c_str());
        chk(rs.oracle_steps == 0, (std::string(name) + " had oracle steps").c_str());
    };

    // 2. LIA overlapping integer bounds inside (not (and ...)) (`scrambled154228.smt2` pattern).
    check_zero_oracle(
        "smtlib-lia-overlapping-bounds",
        "(set-logic LIA)\n"
        "(declare-fun x3 () Int)\n"
        "(declare-fun x1 () Int)\n"
        "(declare-fun x4 () Int)\n"
        "(assert (and (>= x1 (* x4 2)) (<= x3 x4) (<= 4 x4)))\n"
        "(assert (not (and (>= x4 1) (>= x4 0) (<= 3 x4) "
        "(exists ((x2 Int)) (and (>= x1 (* 2 x2)) (<= x3 (+ 3 x2)) (<= 4 x2))) (<= 2 x4))))\n"
        "(check-sat)\n");

    // 3. Deep chained define-fun (> 128 levels, `QF_UFLRA/scrambled240851.smt2` pattern).
    {
        std::ostringstream ss;
        ss << "(set-logic QF_UFLRA)\n(declare-fun p () Bool)\n"
           << "(define-fun d0 () Bool (and p (not p)))\n";
        for (int i = 1; i <= 200; ++i) {
            ss << "(define-fun d" << i << " () Bool (and d" << (i - 1) << " true))\n";
        }
        ss << "(assert d200)\n(check-sat)\n";
        check_zero_oracle("smtlib-deep-define-fun-chain", ss.str());
    }

    // 4. Deep nested forall/=>/define-fun (> 128 levels, `AUFDTLIRA/scrambled283128.smt2` pattern).
    {
        std::ostringstream ss;
        ss << "(set-logic AUFLIA)\n(declare-fun p (Int) Bool)\n"
           << "(define-fun def_true () Bool true)\n(assert (not (forall ((x Int)) ";
        for (int i = 0; i < 160; ++i) ss << "(=> def_true ";
        ss << "(or (p x) (not (p x)))";
        for (int i = 0; i < 160; ++i) ss << ")";
        ss << ")))\n(check-sat)\n";
        check_zero_oracle("smtlib-deep-quant-implication", ss.str());
    }

    // 5. RecyclePivots (Pass 2) must track `quant` leaf conclusions identically to Pass 1
    // (`UFIDL/scrambled332639.smt2` / `LIA/scrambled405526.smt2` regression).
    check_zero_oracle(
        "smtlib-rpi-quant-leaf-ufidl",
        "(set-logic UFIDL)\n"
        "(declare-fun x22 () Int)\n(declare-fun x51 () Int)\n(declare-fun x17 () Int)\n"
        "(declare-fun x9 () Int)\n(declare-fun x27 () Int)\n(declare-fun x10 () Int)\n"
        "(declare-fun x25 () Int)\n"
        "(declare-fun x53 (Int Int) Int)\n(declare-fun x16 (Int Int) Int)\n"
        "(declare-fun x11 (Int Int) Int)\n(declare-fun x5 (Int Int) Int)\n"
        "(declare-fun x23 (Int Int) Int)\n(declare-fun x14 (Int Int) Int)\n"
        "(declare-fun x20 (Int Int) Int)\n(declare-fun x3 (Int Int) Int)\n"
        "(assert (forall ((a Int) (b Int)) (= (= (x53 a b) x22) (<= a b))))\n"
        "(assert (forall ((a Int) (b Int)) (= (= (x20 a b) x22) (= a b))))\n"
        "(assert (forall ((a Int) (b Int)) (= (= (x11 a b) x22) (and (= a x22) (= b x22)))))\n"
        "(assert (forall ((a Int) (b Int)) (= (= (x16 a b) x22) (>= a b))))\n"
        "(assert (forall ((a Int) (b Int)) (= (= (x14 a b) x22) (> a b))))\n"
        "(assert (forall ((a Int) (b Int)) (= (= (x23 a b) x22) (< a b))))\n"
        "(assert (forall ((a Int) (b Int)) (= (= (x3 a b) x22) (not (= a b)))))\n"
        "(assert (forall ((a Int) (b Int)) (= (= (x5 a b) x22) (or (= b x22) (= a x22)))))\n"
        "(assert (let ((x28 (= x51 x17))) "
        "(let ((x38 (>= x9 x27)) (x48 (= x10 x22)) (x12 (<= x9 x27)) "
        "(x13 (or (> x51 x17) x28 (not x28) (< x51 x17))) (x15 (= x25 x22))) "
        "(not (=> (=> (=> true (=> (= x9 x27) (=> (= x10 (x11 (x11 (x5 (x5 (x5 (x23 x51 x17) (x14 x51 x17)) (x20 x51 x17)) (x3 x51 x17)) (x16 x9 x27)) (x53 x9 x27))) "
        "(and x12 x13 (=> (and x12 x13 x38) (and (=> x48 (=> true true)) x48)) x38)))) x15) x15)))))\n"
        "(check-sat)\n");

    std::cout << "[PASS] test_smtlib_probe_regressions\n";
}

int run_proof_interp_tests() {
    test_resolute_and_array_interpolator();
    test_dt_interp_aux_purify_and_divlcm();
    test_model_prover_affine_cc_and_poly_mul();
    test_recycle_pivots_and_resolute_exact();
    test_decoupled_unsat_core();
    test_alethe_export_and_check();
    test_dt_backtrack_soundness();
    test_root_resolute_dag_rpi_gcd_and_array_strictness();
    test_phase1_strict_checker_and_model_prover();
    test_phase2_proof_tracker_and_provenance();
    test_phase3_proof_simplifier_lowering();
    test_native_resolute_quant_and_preproc();
    test_scaled_trichotomy_and_strict_farkas();
    test_java_smtinterpol_parity_and_strictness();
    test_smtlib_probe_regressions();
    std::cout << "All proof/interp tests passed!\n";
    return 0;
}
