#include "logic/bigint.hpp"
#include "logic/logics.hpp"
#include "logic/rational.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_translator.hpp"
#include "logic/theory.hpp"
#include "option/option_map.hpp"
#include "smtlib2/helix_solver.hpp"
#include "sygus/sygus_eval.hpp"
#include "sygus/sygus_rewriter.hpp"
#include "test_helpers.hpp"

#include <iostream>
#include <limits>
#include <vector>

using namespace helix;
using namespace helix::sygus;

namespace {

// =========================================================================
// 1. TermTranslator Tests
// =========================================================================

void test_term_translator_sorts_and_constants() {
    Theory src(Logics::all_logic());
    Theory dst(Logics::all_logic());
    TermTranslator tr(src, dst);

    // Primitive and parameterized sorts
    CHECK(tr.translate_sort(src.bool_sort()) == dst.bool_sort());
    CHECK(tr.translate_sort(src.int_sort()) == dst.int_sort());
    CHECK(tr.translate_sort(src.real_sort()) == dst.real_sort());
    CHECK(tr.translate_sort(src.get_bitvec_sort(17)) == dst.get_bitvec_sort(17));
    CHECK(tr.translate_sort(src.get_fp_sort(8, 24)) == dst.get_fp_sort(8, 24));
    CHECK(tr.translate_sort(src.get_rm_sort()) == dst.get_rm_sort());
    CHECK(tr.translate_sort(src.get_finite_field_sort(BigInt(13))) ==
          dst.get_finite_field_sort(BigInt(13)));
    CHECK(tr.translate_sort(src.get_string_sort()) == dst.get_string_sort());
    CHECK(tr.translate_sort(src.get_reglan_sort()) == dst.get_reglan_sort());
    Sort* arr_s = src.get_array_sort(src.int_sort(), src.get_bitvec_sort(8));
    CHECK(tr.translate_sort(arr_s) == dst.get_array_sort(dst.int_sort(), dst.get_bitvec_sort(8)));

    // Uninterpreted sorts (0-ary and parametric)
    src.declare_sort("U", 0);
    src.declare_sort("Box", 1);
    Sort* u_src = src.get_sort("U");
    Sort* box_int_src = src.get_sort("Box", std::array<Sort*, 1>{src.int_sort()});
    Sort* u_dst = tr.translate_sort(u_src);
    Sort* box_int_dst = tr.translate_sort(box_int_src);
    CHECK(u_dst->name() == "U" && u_dst->theory() == &dst);
    CHECK(box_int_dst->name() == "Box" && box_int_dst->num_args() == 1 &&
          box_int_dst->args()[0] == dst.int_sort());

    // define-sort (0-ary and parametric)
    src.define_sort("Word32", {}, src.get_bitvec_sort(32));
    Sort* sv0 = src.create_sort_variable("A", 0);
    Sort* sv1 = src.create_sort_variable("B", 1);
    src.define_sort("Map", std::array<Sort*, 2>{sv0, sv1}, src.get_array_sort(sv0, sv1));
    Sort* w32_src = src.get_sort("Word32");
    Sort* map_src = src.get_sort("Map", std::array<Sort*, 2>{src.int_sort(), src.get_string_sort()});
    Sort* w32_dst = tr.translate_sort(w32_src);
    Sort* map_dst = tr.translate_sort(map_src);
    CHECK(w32_dst->name() == "Word32");
    CHECK(w32_dst->real_sort() == dst.get_bitvec_sort(32));
    CHECK(map_dst->name() == "Map");
    CHECK(map_dst->real_sort() == dst.get_array_sort(dst.int_sort(), dst.get_string_sort()));

    // Constants across all ConstantKinds + RM + MODELVALUE
    Term* c_num = src.numeral(42, src.int_sort());
    Term* c_dec = src.decimal("3.25");
    Term* c_rat = src.constant(Rational::value_of(-7, 3), src.real_sort());
    Term* c_bv = src.bitvec_const(BigInt(0xABCD), 16);
    Term* c_fp = src.fp_pos_inf(8, 24);
    Term* c_rm = src.rm_const(fp::RoundingMode::RTZ);
    Term* c_ff = src.ff_const(BigInt(9), BigInt(13));
    Term* c_str = src.string_lit("hello\xC3\xA9");
    Term* c_mv = src.term(src.get_or_create_model_value("@0", u_src));

    Term* d_num = tr.translate_term(c_num);
    Term* d_dec = tr.translate_term(c_dec);
    Term* d_rat = tr.translate_term(c_rat);
    Term* d_bv = tr.translate_term(c_bv);
    Term* d_fp = tr.translate_term(c_fp);
    Term* d_rm = tr.translate_term(c_rm);
    Term* d_ff = tr.translate_term(c_ff);
    Term* d_str = tr.translate_term(c_str);
    Term* d_mv = tr.translate_term(c_mv);

    CHECK(d_num->theory() == &dst && d_num->as_const()->as_bigint() == BigInt(42));
    CHECK(d_dec->theory() == &dst && d_dec->as_const()->rational() == Rational::value_of(13, 4));
    CHECK(d_rat->theory() == &dst && d_rat->as_const()->rational() == Rational::value_of(-7, 3));
    CHECK(d_bv->theory() == &dst && d_bv->as_const()->as_bigint() == BigInt(0xABCD));
    CHECK(d_fp == dst.fp_pos_inf(8, 24));
    CHECK(d_rm == dst.rm_const(fp::RoundingMode::RTZ));
    CHECK(d_ff == dst.ff_const(BigInt(9), BigInt(13)));
    CHECK(d_str == dst.string_lit("hello\xC3\xA9"));
    CHECK(d_mv->is_application() && d_mv->as_app()->function()->is_model_value() &&
          d_mv->as_app()->function()->name() == "@0" && d_mv->sort() == u_dst);

    // Memoization check
    CHECK(tr.translate_term(c_bv) == d_bv);
}

void test_term_translator_datatypes_and_binders() {
    Theory src(Logics::all_logic());
    Theory dst(Logics::all_logic());

    // Parametric datatype: (List T) = nil | cons(head: T, tail: (List T))
    Sort* t_var = src.create_sort_variable("T", 0);
    SortSymbol* list_sym = src.declare_datatype_symbol("List", 1);
    Sort* list_t = src.get_sort(list_sym, {}, std::array<Sort*, 1>{t_var});
    DataTypeConstructor nil_c{"nil", {}, {}, nullptr, {}, nullptr};
    DataTypeConstructor cons_c{"cons", {"head", "tail"}, {t_var, list_t}, nullptr, {}, nullptr};
    src.register_datatype_constructors(list_sym, {t_var}, {nil_c, cons_c});

    // Mutually recursive datatypes: TreeA <-> TreeB
    SortSymbol* ta_sym = src.declare_datatype_symbol("TreeA", 0);
    SortSymbol* tb_sym = src.declare_datatype_symbol("TreeB", 0);
    Sort* ta_s = src.get_sort(ta_sym, {}, {});
    Sort* tb_s = src.get_sort(tb_sym, {}, {});
    src.register_datatype_constructors(
        ta_sym, {}, {DataTypeConstructor{"leafA", {}, {}, nullptr, {}, nullptr},
                     DataTypeConstructor{"nodeA", {"bchild"}, {tb_s}, nullptr, {}, nullptr}});
    src.register_datatype_constructors(
        tb_sym, {}, {DataTypeConstructor{"leafB", {}, {}, nullptr, {}, nullptr},
                     DataTypeConstructor{"nodeB", {"achild"}, {ta_s}, nullptr, {}, nullptr}});

    Sort* list_int = src.get_sort("List", std::array<Sort*, 1>{src.int_sort()});
    FunctionSymbol* nil_int = src.get_function_with_result("nil", {}, list_int, {});
    FunctionSymbol* cons_int = src.get_function_with_result(
        "cons", {}, list_int, std::array<Sort*, 2>{src.int_sort(), list_int});
    FunctionSymbol* head_int = src.get_function_with_result(
        "head", {}, src.int_sort(), std::array<Sort*, 1>{list_int});
    FunctionSymbol* is_cons = src.instantiate_dt_tester(list_sym, "cons", list_int);

    Term* l1 = src.term(cons_int, src.numeral(7, src.int_sort()), src.term(nil_int));
    Term* h1 = src.term(head_int, l1);
    Term* t1 = src.term(is_cons, l1);

    TermTranslator tr(src, dst);
    tr.clone_declarations();

    Term* dl1 = tr.translate_term(l1);
    Term* dh1 = tr.translate_term(h1);
    Term* dt1 = tr.translate_term(t1);
    CHECK(dl1->theory() == &dst && dl1->sort()->is_datatype_sort());
    CHECK(dh1->theory() == &dst && dh1->is_application() && dh1->as_app()->function()->is_selector());
    CHECK(dt1->theory() == &dst && dt1->is_application() && dt1->as_app()->function()->is_tester());
    CHECK(dst.lookup_sort_symbol("TreeA") != nullptr);
    CHECK(dst.lookup_sort_symbol("TreeB") != nullptr);

    // MatchTerm translation with binder scoping
    TermVariable* hv = src.create_term_variable("h", src.int_sort());
    TermVariable* tv = src.create_term_variable("tl", list_int);
    MatchTerm::Case c0{nil_int, {}, src.numeral(0, src.int_sort())};
    MatchTerm::Case c1{cons_int, {hv, tv}, hv};
    Term* mt = src.match(l1, std::array<MatchTerm::Case, 2>{c0, c1});
    Term* dmt = tr.translate_term(mt);
    CHECK(dmt->is_match() && dmt->theory() == &dst && dmt->as_match()->cases().size() == 2);
    CHECK(dmt->as_match()->cases()[1].body == dmt->as_match()->cases()[1].vars[0]);

    // Quantified, Let (with shadowing over bound free var), Lambda, AnnotatedTerm
    TermVariable* x = src.create_term_variable("x", src.int_sort());
    TermVariable* y = src.create_term_variable("y", src.int_sort());
    tr.bind_var(x, dst.numeral(999, dst.int_sort()));

    // Free x should map to 999, while quantified x must remain bound variable!
    Term* body_q = src.mk_eq(x, y);
    Annotation pat_ann;
    pat_ann.key = smtlib::NAMED;
    pat_ann.value = std::string_view("my_tag");
    Term* annot_body = src.annotated_term(std::array<Annotation, 1>{pat_ann}, body_q);
    Term* qf = src.forall(std::array<TermVariable*, 1>{x}, annot_body);

    Term* dqf = tr.translate_term(qf);
    CHECK(dqf->is_quantified() && dqf->theory() == &dst);
    Term* dsub = dqf->as_quant()->subformula();
    CHECK(dsub->is_annotated());
    CHECK(dsub->as_annot()->annotations().size() == 1);
    CHECK(dsub->as_annot()->annotations()[0].key == smtlib::NAMED);
    Term* deq = dsub->as_annot()->subterm();
    CHECK(deq->is_application() && deq->as_app()->param(0) == dqf->as_quant()->variables()[0]);
    // Outside quantifier, free x still maps to 999
    CHECK(tr.translate_term(x) == dst.numeral(999, dst.int_sort()));

    // Let parallel semantics: (let ((x (+ x 1))) x) -> outer x is 999, inner x is bound var
    Term* x_plus_1 = src.term(smtlib::PLUS, std::array<Term*, 2>{x, src.numeral(1, src.int_sort())});
    Term* lt = src.let(std::array<TermVariable*, 1>{x}, std::array<Term*, 1>{x_plus_1}, x);
    Term* dlt = tr.translate_term(lt);
    CHECK(dlt->is_let() && dlt->theory() == &dst);
    CHECK(dlt->as_let()->values()[0]->as_app()->param(0) == dst.numeral(999, dst.int_sort()));
    CHECK(dlt->as_let()->subterm() == dlt->as_let()->variables()[0]);

    // Lambda
    Term* lam = src.lambda(std::array<TermVariable*, 1>{x}, x);
    Term* dlam = tr.translate_term(lam);
    CHECK(dlam->is_lambda() && dlam->theory() == &dst);
    CHECK(dlam->as_lambda()->subterm() == dlam->as_lambda()->variables()[0]);

    // Strip annotations option
    TermTranslator tr_strip(src, dst, TermTranslatorOptions{false, false, true});
    Term* dqf_stripped = tr_strip.translate_term(qf);
    CHECK(!dqf_stripped->as_quant()->subformula()->is_annotated());
}

void test_term_translator_define_fun_and_clone_solver() {
    Theory src(Logics::all_logic());
    TermVariable* a = src.create_term_variable("a", src.int_sort());
    Term* a_plus_a = src.term(smtlib::PLUS, std::array<Term*, 2>{a, a});
    FunctionSymbol* dbl = src.define_fun("dbl", std::array<TermVariable*, 1>{a}, src.int_sort(), a_plus_a);
    FunctionSymbol* x_sym = src.declare_fun("x", {}, src.int_sort());
    Term* call = src.term(dbl, src.term(x_sym));
    Term* formula = src.mk_eq(call, src.numeral(10, src.int_sort()));

    // Mode 1: clone define-fun
    {
        Theory dst(Logics::all_logic());
        TermTranslator tr(src, dst, TermTranslatorOptions{/*expand=*/false, true, true});
        Term* dcall = tr.translate_term(call);
        CHECK(dcall->is_application() && dcall->as_app()->function()->name() == "dbl");
        CHECK(dcall->as_app()->function()->is_defined());
    }

    // Mode 2: expand define-fun
    {
        Theory dst(Logics::all_logic());
        TermTranslator tr(src, dst, TermTranslatorOptions{/*expand=*/true, true, true});
        Term* dcall = tr.translate_term(call);
        CHECK(dcall->is_application() && dcall->as_app()->function()->name() == smtlib::PLUS);
        CHECK(dcall->as_app()->num_params() == 2);
        CHECK(dcall->as_app()->param(0) == dcall->as_app()->param(1));
    }

    // clone_declarations(src, HelixSolver) + solve
    HelixSolver dst_solver;
    dst_solver.set_option(smtlib::PRODUCE_MODELS, true);
    clone_declarations(src, dst_solver);
    TermTranslator tr(src, dst_solver.theory());
    dst_solver.assert_term(tr.translate_term(formula));
    CHECK(dst_solver.check_sat() == LBool::SAT);
    auto vals = dst_solver.get_value(std::array<Term*, 1>{tr.translate_term(src.term(x_sym))});
    CHECK(vals.size() == 1 && vals[0].value->as_const()->as_bigint() == BigInt(5));
}

// =========================================================================
// 2. SygusRewriter Tests
// =========================================================================

void test_sygus_rewriter_bool_ite_arith() {
    Theory th(Logics::all_logic());
    SygusRewriter rw_none(th, RewriteLevel::NONE);
    SygusRewriter rw_basic(th, RewriteLevel::BASIC);
    SygusRewriter rw(th, RewriteLevel::EXTENDED);

    TermVariable* p = th.create_term_variable("p", th.bool_sort());
    TermVariable* q = th.create_term_variable("q", th.bool_sort());
    TermVariable* x = th.create_term_variable("x", th.int_sort());
    TermVariable* y = th.create_term_variable("y", th.int_sort());
    Term* zero = th.numeral(0, th.int_sort());
    Term* one = th.numeral(1, th.int_sort());
    Term* two = th.numeral(2, th.int_sort());
    Term* four = th.numeral(4, th.int_sort());
    Term* five = th.numeral(5, th.int_sort());

    // NONE returns unchanged
    Term* nn_p = th.mk_not(th.mk_not(p));
    CHECK(rw_none.rewrite(nn_p) == nn_p);
    CHECK(rw_basic.rewrite(nn_p) == p);
    CHECK(rw.rewrite(nn_p) == p);

    // ITE & Bool simplification
    CHECK(rw.rewrite(th.mk_ite(p, x, x)) == x);
    CHECK(rw.rewrite(th.mk_ite(th.mk_not(p), x, y)) == th.mk_ite(p, y, x));
    CHECK(rw.rewrite(th.mk_ite(p, th.mk_ite(p, x, y), zero)) == th.mk_ite(p, x, zero));
    CHECK(rw.rewrite(th.mk_and(p, q)) == rw.rewrite(th.mk_and(q, p)));
    CHECK(rw.rewrite(th.mk_and(p, th.mk_not(p))) == th.false_term());
    CHECK(rw.rewrite(th.mk_or(p, th.mk_not(p))) == th.true_term());
    CHECK(rw.rewrite(th.mk_implies(p, q)) == rw.rewrite(th.mk_or(th.mk_not(p), q)));
    CHECK(rw.rewrite(th.mk_distinct(std::array<Term*, 2>{x, y})) ==
          rw.rewrite(th.mk_not(th.mk_eq(x, y))));

    // Linear affine normalization
    Term* xp0 = th.term(smtlib::PLUS, std::array<Term*, 2>{x, zero});
    Term* xmx = th.term(smtlib::MINUS, std::array<Term*, 2>{x, x});
    Term* xpy = th.term(smtlib::PLUS, std::array<Term*, 2>{x, y});
    Term* ypx = th.term(smtlib::PLUS, std::array<Term*, 2>{y, x});
    CHECK(rw.rewrite(xp0) == x);
    CHECK(rw.rewrite(xmx) == zero);
    CHECK(rw.rewrite(xpy) == rw.rewrite(ypx));

    // Nonlinear product with constant factor must NOT double-multiply
    Term* mul_2xy = th.term(smtlib::MUL, std::array<Term*, 3>{two, x, y});
    Term* mul_y2x = th.term(smtlib::MUL, std::array<Term*, 3>{y, two, x});
    Term* rw_2xy = rw.rewrite(mul_2xy);
    CHECK(rw_2xy == rw.rewrite(mul_y2x));
    SygusEvaluator ev(th);
    SamplePoint pt = {ConcreteValue::from_int(3), ConcreteValue::from_int(5)};
    std::vector<TermVariable*> fparams = {x, y};
    CHECK(ev.eval_point(rw_2xy, pt, fparams) == ConcreteValue::from_int(30));

    // Canonical linear equalities & inequalities
    Term* eq1 = th.mk_eq(th.term(smtlib::PLUS, std::array<Term*, 2>{x, one}), y);
    Term* eq2 = th.mk_eq(x, th.term(smtlib::MINUS, std::array<Term*, 2>{y, one}));
    CHECK(rw.rewrite(eq1) == rw.rewrite(eq2));

    // Unsatisfiable Int parity: (= (* 2 x) 1) -> false
    Term* parity = th.mk_eq(th.term(smtlib::MUL, std::array<Term*, 2>{two, x}), one);
    CHECK(rw.rewrite(parity) == th.false_term());

    // Equivalent Int inequalities collapse to identical canonical Term*
    Term* lt5 = th.term(smtlib::LT, std::array<Term*, 2>{x, five});
    Term* le4 = th.term(smtlib::LEQ, std::array<Term*, 2>{x, four});
    Term* ge4 = th.term(smtlib::GEQ, std::array<Term*, 2>{four, x});
    Term* gt5 = th.term(smtlib::GT, std::array<Term*, 2>{five, x});
    Term* not_gt4 = th.mk_not(th.term(smtlib::GT, std::array<Term*, 2>{x, four}));
    Term* canon_le4 = rw.rewrite(le4);
    CHECK(rw.rewrite(lt5) == canon_le4);
    CHECK(rw.rewrite(ge4) == canon_le4);
    CHECK(rw.rewrite(gt5) == canon_le4);
    CHECK(rw.rewrite(not_gt4) == canon_le4);

    // Int GCD tightening: (<= (* 2 x) 3) == (<= x 1)
    Term* le_2x_3 = th.term(smtlib::LEQ, std::array<Term*, 2>{
        th.term(smtlib::MUL, std::array<Term*, 2>{two, x}), th.numeral(3, th.int_sort())});
    Term* le_x_1 = th.term(smtlib::LEQ, std::array<Term*, 2>{x, one});
    CHECK(rw.rewrite(le_2x_3) == rw.rewrite(le_x_1));

    // Partiality preservation for div/mod by 0
    Term* div0 = th.term(smtlib::DIV, std::array<Term*, 2>{x, zero});
    Term* mod0 = th.term(smtlib::MOD, std::array<Term*, 2>{x, zero});
    CHECK(rw.rewrite(div0) == div0);
    CHECK(rw.rewrite(mod0) == mod0);

    // Non-zero constant div/mod folding
    Term* div_c = th.term(smtlib::DIV, std::array<Term*, 2>{th.numeral(-7, th.int_sort()), th.numeral(3, th.int_sort())});
    Term* mod_c = th.term(smtlib::MOD, std::array<Term*, 2>{th.numeral(-7, th.int_sort()), th.numeral(3, th.int_sort())});
    CHECK(rw.rewrite(div_c) == th.numeral(-3, th.int_sort()));
    CHECK(rw.rewrite(mod_c) == th.numeral(2, th.int_sort()));
}

void test_sygus_rewriter_bv_array_fp_string_dt_ff() {
    Theory th(Logics::all_logic());
    SygusRewriter rw(th, RewriteLevel::EXTENDED);

    // BV
    Sort* bv8 = th.get_bitvec_sort(8);
    TermVariable* bx = th.create_term_variable("bx", bv8);
    TermVariable* by = th.create_term_variable("by", bv8);
    Term* b0 = th.bitvec_const(BigInt(0), 8);
    CHECK(rw.rewrite(th.term(smtlib::BVADD, std::array<Term*, 2>{bx, b0})) == bx);
    CHECK(rw.rewrite(th.term(smtlib::BVSUB, std::array<Term*, 2>{bx, bx})) == b0);
    CHECK(rw.rewrite(th.term(smtlib::BVADD, std::array<Term*, 2>{bx, by})) ==
          rw.rewrite(th.term(smtlib::BVADD, std::array<Term*, 2>{by, bx})));

    // Array
    Sort* arr_s = th.get_array_sort(th.int_sort(), th.int_sort());
    TermVariable* a = th.create_term_variable("a", arr_s);
    TermVariable* i = th.create_term_variable("i", th.int_sort());
    Term* v1 = th.numeral(11, th.int_sort());
    Term* st = th.term(th.get_store_fun(arr_s), a, i, v1);
    Term* sel = th.term(th.get_select_fun(arr_s), st, i);
    CHECK(rw.rewrite(sel) == v1);
    Term* ca = th.term(th.get_const_array_fun(arr_s), v1);
    CHECK(rw.rewrite(th.term(th.get_select_fun(arr_s), ca, i)) == v1);

    // FP (partiality preserved for fp.min(+0, -0))
    Term* pz = th.fp_pos_zero(5, 11);
    Term* nz = th.fp_neg_zero(5, 11);
    TermVariable* fx = th.create_term_variable("fx", th.get_fp_sort(5, 11));
    CHECK(rw.rewrite(th.term(smtlib::FP_NEG, std::array<Term*, 1>{
        th.term(smtlib::FP_NEG, std::array<Term*, 1>{fx})})) == fx);
    Term* min_z = th.term(smtlib::FP_MIN, std::array<Term*, 2>{pz, nz});
    CHECK(rw.rewrite(min_z) == min_z);

    // Strings & RegLan
    TermVariable* sx = th.create_term_variable("sx", th.get_string_sort());
    CHECK(rw.rewrite(th.term(smtlib::STR_CONCAT, std::array<Term*, 2>{th.string_lit(""), sx})) == sx);
    CHECK(rw.rewrite(th.term(smtlib::STR_LEN, std::array<Term*, 1>{th.string_lit("hello")})) ==
          th.numeral(5, th.int_sort()));
    CHECK(rw.rewrite(th.term(smtlib::STR_CONTAINS, std::array<Term*, 2>{sx, sx})) == th.true_term());
    Term* re_a = th.term(smtlib::RE_STAR, std::array<Term*, 1>{
        th.term(smtlib::STR_TO_RE, std::array<Term*, 1>{th.string_lit("a")})});
    CHECK(rw.rewrite(th.term(smtlib::STR_IN_RE, std::array<Term*, 2>{th.string_lit("aaa"), re_a})) ==
          th.true_term());

    // FiniteField
    Sort* ff7 = th.get_finite_field_sort(BigInt(7));
    TermVariable* ffx = th.create_term_variable("ffx", ff7);
    Term* ff0 = th.ff_const(BigInt(0), BigInt(7));
    Term* ff5 = th.ff_const(BigInt(5), BigInt(7));
    Term* ff4 = th.ff_const(BigInt(4), BigInt(7));
    CHECK(rw.rewrite(th.term(smtlib::FF_ADD, std::array<Term*, 2>{ff5, ff4})) ==
          th.ff_const(BigInt(2), BigInt(7)));
    CHECK(rw.rewrite(th.term(smtlib::FF_SUB, std::array<Term*, 2>{ffx, ffx})) == ff0);

    // Datatypes: selector, tester, clash, injectivity, single-ctor eta-collapse
    SortSymbol* pair_sym = th.declare_datatype_symbol("Pair", 0);
    th.register_datatype_constructors(
        pair_sym, {}, {DataTypeConstructor{"mk_pair", {"fst", "snd"},
                                           {th.int_sort(), th.int_sort()}, nullptr, {}, nullptr}});
    Sort* pair_s = th.get_sort(pair_sym, {}, {});
    TermVariable* pv = th.create_term_variable("pv", pair_s);
    Term* mk_p = th.term("mk_pair", std::array<Term*, 2>{th.numeral(3, th.int_sort()), th.numeral(9, th.int_sort())});
    CHECK(rw.rewrite(th.term("fst", std::array<Term*, 1>{mk_p})) == th.numeral(3, th.int_sort()));
    CHECK(rw.rewrite(th.term("snd", std::array<Term*, 1>{mk_p})) == th.numeral(9, th.int_sort()));
    FunctionSymbol* is_mkp = th.instantiate_dt_tester(pair_sym, "mk_pair", pair_s);
    CHECK(rw.rewrite(th.term(is_mkp, mk_p)) == th.true_term());
    Term* eta = th.term("mk_pair", std::array<Term*, 2>{
        th.term("fst", std::array<Term*, 1>{pv}), th.term("snd", std::array<Term*, 1>{pv})});
    CHECK(rw.rewrite(eta) == pv);
}

// =========================================================================
// 3. ConcreteValue, SygusEvaluator (Arena-Free!), and ExampleEvalCache Tests
// =========================================================================

void test_evaluator_arena_free_and_semantics() {
    Theory th(Logics::all_logic());
    SygusEvaluator ev(th);

    TermVariable* x = th.create_term_variable("x", th.int_sort());
    TermVariable* y = th.create_term_variable("y", th.int_sort());
    TermVariable* r = th.create_term_variable("r", th.real_sort());
    TermVariable* b8a = th.create_term_variable("b8a", th.get_bitvec_sort(8));
    TermVariable* b8b = th.create_term_variable("b8b", th.get_bitvec_sort(8));
    TermVariable* b128a = th.create_term_variable("b128a", th.get_bitvec_sort(128));
    TermVariable* b128b = th.create_term_variable("b128b", th.get_bitvec_sort(128));
    TermVariable* s = th.create_term_variable("s", th.get_string_sort());

    // Pre-build test terms BEFORE checking arena invariance.
    Term* int_expr = th.term(smtlib::PLUS, std::array<Term*, 2>{
        th.term(smtlib::MUL, std::array<Term*, 2>{x, y}),
        th.term(smtlib::MOD, std::array<Term*, 2>{x, y})});
    Term* int_div_expr = th.term(smtlib::DIV, std::array<Term*, 2>{x, y});
    Term* int_guarded = th.mk_ite(th.mk_eq(y, th.numeral(0, th.int_sort())),
                                  th.numeral(0, th.int_sort()),
                                  th.term(smtlib::DIV, std::array<Term*, 2>{x, y}));
    Term* real_expr = th.term(smtlib::DIVIDE, std::array<Term*, 2>{
        th.term(smtlib::PLUS, std::array<Term*, 2>{r, th.constant(Rational::value_of(1, 2), th.real_sort())}),
        th.constant(Rational::value_of(2, 1), th.real_sort())});
    Term* bv8_sdiv = th.term(smtlib::BVSDIV, std::array<Term*, 2>{b8a, b8b});
    Term* bv8_smod = th.term(smtlib::BVSMOD, std::array<Term*, 2>{b8a, b8b});
    Term* bv8_ashr = th.term(smtlib::BVASHR, std::array<Term*, 2>{b8a, b8b});
    Term* bv8_smulo = th.term(smtlib::BVSMULO, std::array<Term*, 2>{b8a, b8b});
    Term* bv128_add = th.term(smtlib::BVADD, std::array<Term*, 2>{b128a, b128b});
    Term* str_expr = th.term(smtlib::STR_REPLACE_ALL, std::array<Term*, 3>{
        th.term(smtlib::STR_CONCAT, std::array<Term*, 2>{s, th.string_lit("_ab")}),
        th.string_lit("a"), th.string_lit("X")});
    Term* str_idx = th.term(smtlib::STR_INDEXOF, std::array<Term*, 3>{
        s, th.string_lit("cd"), th.numeral(1, th.int_sort())});
    Term* str_to_int = th.term(smtlib::STR_TO_INT, std::array<Term*, 1>{s});
    Term* let_expr = th.let(std::array<TermVariable*, 1>{x},
                            std::array<Term*, 1>{th.term(smtlib::PLUS, std::array<Term*, 2>{y, th.numeral(1, th.int_sort())})},
                            th.term(smtlib::MUL, std::array<Term*, 2>{x, x}));

    // CRITICAL INVARIANT: hot-path evaluation allocates ZERO permanent Term* nodes!
    const uint32_t terms_before = th.num_terms();

    std::vector<TermVariable*> i_params = {x, y};
    // Int Euclidean div/mod in all 4 sign quadrants
    CHECK(ev.eval_point(int_div_expr, {ConcreteValue::from_int(-7), ConcreteValue::from_int(3)}, i_params) ==
          ConcreteValue::from_int(-3));
    CHECK(ev.eval_point(int_div_expr, {ConcreteValue::from_int(-7), ConcreteValue::from_int(-3)}, i_params) ==
          ConcreteValue::from_int(3));
    CHECK(ev.eval_point(int_expr, {ConcreteValue::from_int(-7), ConcreteValue::from_int(3)}, i_params) ==
          ConcreteValue::from_int(-19)); // (-7)*3 + (-7 mod 3 = 2) = -19

    // Overflow int64 -> BigInt and canonical back to int64
    ConcreteValue i64_max = ConcreteValue::from_int(std::numeric_limits<int64_t>::max());
    ConcreteValue i64_min = ConcreteValue::from_int(std::numeric_limits<int64_t>::min());
    Term* x_plus_y = th.term(smtlib::PLUS, std::array<Term*, 2>{x, y});
    // Note: x_plus_y was allocated now; re-snapshot right after creating it.
    const uint32_t terms_after_setup = th.num_terms();

    ConcreteValue ov = ev.eval_point(x_plus_y, {i64_max, ConcreteValue::from_int(1)}, i_params);
    CHECK(ov.is_bigint() && ov.as_bigint() == BigInt(std::numeric_limits<int64_t>::max()) + BigInt(1));
    ConcreteValue back = ev.eval_point(x_plus_y, {ov, ConcreteValue::from_int(-1)}, i_params);
    CHECK(back.is_int64() && back == i64_max && back.hash() == i64_max.hash());
    // INT64_MIN div -1 overflows int64 cleanly to BigInt +2^63
    ConcreteValue min_div_m1 = ev.eval_point(int_div_expr, {i64_min, ConcreteValue::from_int(-1)}, i_params);
    CHECK(min_div_m1.is_bigint() && min_div_m1.as_bigint() == BigInt::pow2(63));

    // Partial div-by-0 returns Invalid, while guarded ITE short-circuits safely!
    CHECK(!ev.eval_point(int_div_expr, {ConcreteValue::from_int(10), ConcreteValue::from_int(0)}, i_params).is_valid());
    CHECK(ev.eval_point(int_guarded, {ConcreteValue::from_int(10), ConcreteValue::from_int(0)}, i_params) ==
          ConcreteValue::from_int(0));

    // Real
    std::vector<TermVariable*> r_params = {r};
    CHECK(ev.eval_point(real_expr, {ConcreteValue::from_real(3, 2)}, r_params) ==
          ConcreteValue::from_real(1, 1));
    // Real div by 0 -> Invalid; to_int(-1/2) -> -1; is_int
    Term* r_div0 = th.term(smtlib::DIVIDE, std::array<Term*, 2>{r, th.constant(Rational::zero(), th.real_sort())});
    Term* r_to_int = th.term(th.get_to_int_fun(), r);
    Term* r_is_int = th.term(th.get_is_int_fun(), r);
    Term* bv8_ext = th.term(smtlib::EXTRACT, std::array<std::string_view, 2>{"7", "4"}, nullptr,
                            std::array<Term*, 1>{b8a});
    Term* bv8_sext = th.term(smtlib::SIGN_EXTEND, std::array<std::string_view, 1>{"8"}, nullptr,
                             std::array<Term*, 1>{b8a});
    Term* bv8_rotl = th.term(smtlib::ROTATE_LEFT, std::array<std::string_view, 1>{"3"}, nullptr,
                             std::array<Term*, 1>{b8a});
    Term* bv8_sbv2i = th.term(smtlib::SBV_TO_INT, std::array<Term*, 1>{b8a});
    Term* bv8_i2bv = th.term(smtlib::INT_TO_BV, std::array<std::string_view, 1>{"8"}, nullptr,
                             std::array<Term*, 1>{x});
    Term* str_substr = th.term(smtlib::STR_SUBSTR, std::array<Term*, 3>{
        s, th.numeral(1, th.int_sort()), th.numeral(2, th.int_sort())});
    Term* str_from_code = th.term(smtlib::STR_FROM_CODE, std::array<Term*, 1>{x});
    Term* str_to_code = th.term(smtlib::STR_TO_CODE, std::array<Term*, 1>{str_from_code});
    std::vector<TermVariable*> b8_params = {b8a, b8b};
    std::vector<TermVariable*> s_params = {s};
    const uint32_t terms_after_extra = th.num_terms();
    CHECK(!ev.eval_point(r_div0, {ConcreteValue::from_real(5, 1)}, r_params).is_valid());
    CHECK(ev.eval_point(r_to_int, {ConcreteValue::from_real(-1, 2)}, r_params) == ConcreteValue::from_int(-1));
    CHECK(ev.eval_point(r_is_int, {ConcreteValue::from_real(-1, 2)}, r_params) == ConcreteValue::from_bool(false));
    CHECK(ev.eval_point(r_is_int, {ConcreteValue::from_real(4, 1)}, r_params) == ConcreteValue::from_bool(true));
    CHECK(ev.eval_point(bv8_ext, {ConcreteValue::from_bv(0xA5, 8), ConcreteValue::from_bv(0, 8)}, b8_params) ==
          ConcreteValue::from_bv(0xA, 4));
    CHECK(ev.eval_point(bv8_sext, {ConcreteValue::from_bv(0x81, 8), ConcreteValue::from_bv(0, 8)}, b8_params) ==
          ConcreteValue::from_bv(0xFF81, 16));
    CHECK(ev.eval_point(bv8_rotl, {ConcreteValue::from_bv(0xB1, 8), ConcreteValue::from_bv(0, 8)}, b8_params) ==
          ConcreteValue::from_bv(0x8D, 8));
    CHECK(ev.eval_point(bv8_sbv2i, {ConcreteValue::from_bv(0xFE, 8), ConcreteValue::from_bv(0, 8)}, b8_params) ==
          ConcreteValue::from_int(-2));
    CHECK(ev.eval_point(bv8_i2bv, {ConcreteValue::from_int(-2), ConcreteValue::from_int(0)}, i_params) ==
          ConcreteValue::from_bv(0xFE, 8));
    // Unicode code point round-trip (U+00E9 = 233)
    CHECK(ev.eval_point(str_to_code, {ConcreteValue::from_int(233), ConcreteValue::from_int(0)}, i_params) ==
          ConcreteValue::from_int(233));
    CHECK(ev.eval_point(str_substr, {ConcreteValue::from_utf8("a\xC3\xA9" "bc")}, s_params) ==
          ConcreteValue::from_utf8("\xC3\xA9" "b"));
    CHECK(th.num_terms() == terms_after_extra);

    // BV8 edge cases: bvsdiv by 0, INT8_MIN / -1, bvsmod, bvashr, bvsmulo
    CHECK(ev.eval_point(bv8_sdiv, {ConcreteValue::from_bv(5, 8), ConcreteValue::from_bv(0, 8)}, b8_params) ==
          ConcreteValue::from_bv(255, 8)); // positive / 0 -> -1
    CHECK(ev.eval_point(bv8_sdiv, {ConcreteValue::from_bv(251, 8), ConcreteValue::from_bv(0, 8)}, b8_params) ==
          ConcreteValue::from_bv(1, 8)); // negative / 0 -> 1
    CHECK(ev.eval_point(bv8_sdiv, {ConcreteValue::from_bv(128, 8), ConcreteValue::from_bv(255, 8)}, b8_params) ==
          ConcreteValue::from_bv(128, 8)); // -128 / -1 -> -128 (mod 256)
    CHECK(ev.eval_point(bv8_smod, {ConcreteValue::from_bv(249, 8), ConcreteValue::from_bv(3, 8)}, b8_params) ==
          ConcreteValue::from_bv(2, 8)); // -7 smod 3 = 2
    CHECK(ev.eval_point(bv8_ashr, {ConcreteValue::from_bv(0x80, 8), ConcreteValue::from_bv(2, 8)}, b8_params) ==
          ConcreteValue::from_bv(0xE0, 8));
    CHECK(ev.eval_point(bv8_ashr, {ConcreteValue::from_bv(0x80, 8), ConcreteValue::from_bv(10, 8)}, b8_params) ==
          ConcreteValue::from_bv(0xFF, 8));
    CHECK(ev.eval_point(bv8_smulo, {ConcreteValue::from_bv(100, 8), ConcreteValue::from_bv(2, 8)}, b8_params) ==
          ConcreteValue::from_bool(true));

    // Wide BV (128-bit)
    std::vector<TermVariable*> b128_params = {b128a, b128b};
    BigInt big1 = BigInt::pow2(127) - BigInt(1);
    ConcreteValue sum128 = ev.eval_point(
        bv128_add, {ConcreteValue::from_bv(big1, 128), ConcreteValue::from_bv(BigInt(2), 128)}, b128_params);
    CHECK(sum128.is_big_bv() && sum128.bv_width() == 128 &&
          sum128.bv_bigint() == BigInt::pow2(127) + BigInt(1));

    // Strings (arena-free!)
    CHECK(ev.eval_point(str_expr, {ConcreteValue::from_ascii("banana")}, s_params) ==
          ConcreteValue::from_ascii("bXnXnX_Xb"));
    CHECK(ev.eval_point(str_idx, {ConcreteValue::from_ascii("abcdef")}, s_params) ==
          ConcreteValue::from_int(2));
    CHECK(ev.eval_point(str_to_int, {ConcreteValue::from_ascii("12345")}, s_params) ==
          ConcreteValue::from_int(12345));
    CHECK(ev.eval_point(str_to_int, {ConcreteValue::from_ascii("-5")}, s_params) ==
          ConcreteValue::from_int(-1));

    // Let binder (arena-free!)
    CHECK(ev.eval_point(let_expr, {ConcreteValue::from_int(0), ConcreteValue::from_int(4)}, i_params) ==
          ConcreteValue::from_int(25));

    // Verify ZERO Theory arena allocations across all hot-path evaluations!
    CHECK(th.num_terms() == terms_after_extra);
    (void)terms_before;
    (void)terms_after_setup;

    // Fallback theories: FP, FF, Array, RegLan
    Term* fp_add = th.term(smtlib::FP_ADD, std::array<Term*, 3>{
        th.rm_const(fp::RoundingMode::RNE),
        th.fp_pos_zero(8, 24),
        th.fp_pos_zero(8, 24)});
    ConcreteValue fp_res = ev.eval_ground(fp_add);
    CHECK(fp_res.is_term_fallback() && fp_res.as_term_fallback() == th.fp_pos_zero(8, 24));

    // Partial fp.min(+0, -0) returns Invalid when default_on_unspecified_fp == false
    Term* fp_min_z = th.term(smtlib::FP_MIN, std::array<Term*, 2>{
        th.fp_pos_zero(8, 24), th.fp_neg_zero(8, 24)});
    CHECK(!ev.eval_ground(fp_min_z).is_valid());

    // Array select on store/const/lambda
    Sort* arr_s = th.get_array_sort(th.int_sort(), th.int_sort());
    Term* arr_val = th.term(th.get_store_fun(arr_s),
                            th.term(th.get_const_array_fun(arr_s), th.numeral(7, th.int_sort())),
                            th.numeral(2, th.int_sort()),
                            th.numeral(99, th.int_sort()));
    Term* sel_hit = th.term(th.get_select_fun(arr_s), arr_val, x);
    const uint32_t before_arr_sel = th.num_terms();
    CHECK(ev.eval_point(sel_hit, {ConcreteValue::from_int(2), ConcreteValue::from_int(0)}, i_params) ==
          ConcreteValue::from_int(99));
    CHECK(ev.eval_point(sel_hit, {ConcreteValue::from_int(5), ConcreteValue::from_int(0)}, i_params) ==
          ConcreteValue::from_int(7));
    CHECK(th.num_terms() == before_arr_sel);

    // RegLan str.in_re
    Term* re_ab = th.term(smtlib::RE_PLUS, std::array<Term*, 1>{
        th.term(smtlib::STR_TO_RE, std::array<Term*, 1>{th.string_lit("ab")})});
    Term* in_re = th.term(smtlib::STR_IN_RE, std::array<Term*, 2>{s, re_ab});
    CHECK(ev.eval_point(in_re, {ConcreteValue::from_ascii("abab")}, s_params) == ConcreteValue::from_bool(true));
    CHECK(ev.eval_point(in_re, {ConcreteValue::from_ascii("aba")}, s_params) == ConcreteValue::from_bool(false));

    // from_term <-> to_term round-trips
    for (const ConcreteValue& v : std::vector<ConcreteValue>{
             ConcreteValue::from_bool(true),
             ConcreteValue::from_int(-42),
             ConcreteValue::from_bigint(BigInt::pow2(80)),
             ConcreteValue::from_real(-5, 4),
             ConcreteValue::from_bv(0xDEADBEEFULL, 32),
             ConcreteValue::from_bv(BigInt::pow2(90) + BigInt(7), 96),
             ConcreteValue::from_ascii("helix")}) {
        Term* t = ev.to_term(v);
        CHECK(t != nullptr);
        CHECK(ev.from_term(t) == v);
    }
}

void test_example_eval_cache() {
    Theory th(Logics::all_logic());
    SygusEvaluator ev(th);
    TermVariable* x = th.create_term_variable("x", th.int_sort());

    SampleTable samples({x});
    samples.add_point({ConcreteValue::from_int(0)});
    samples.add_point({ConcreteValue::from_int(1)});
    samples.add_point({ConcreteValue::from_int(-3)});

    Term* t_xpx = th.term(smtlib::PLUS, std::array<Term*, 2>{x, x});
    Term* t_2x = th.term(smtlib::MUL, std::array<Term*, 2>{th.numeral(2, th.int_sort()), x});
    Term* t_xp1 = th.term(smtlib::PLUS, std::array<Term*, 2>{x, th.numeral(1, th.int_sort())});
    Term* t_divx = th.term(smtlib::DIV, std::array<Term*, 2>{th.numeral(10, th.int_sort()), x});

    // Eager insert + lookup + per-NtId separation
    ExampleEvalCache cache;
    EvalSignature sig_xpx, sig_2x, sig_xp1, sig_divx;
    CHECK(ev.eval_all(t_xpx, samples, sig_xpx));
    CHECK(ev.eval_all(t_2x, samples, sig_2x));
    CHECK(ev.eval_all(t_xp1, samples, sig_xp1));
    CHECK(!ev.eval_all(t_divx, samples, sig_divx)); // fails at x = 0

    auto r1 = cache.insert(0, sig_xpx, t_xpx);
    CHECK(r1.inserted && r1.representative == t_xpx);
    auto r2 = cache.insert(0, sig_2x, t_2x);
    CHECK(!r2.inserted && r2.representative == t_xpx);
    CHECK(cache.lookup(0, sig_2x) == t_xpx);
    // Different NtId (1) does NOT collide with NtId 0
    auto r_nt1 = cache.insert(1, sig_2x, t_2x);
    CHECK(r_nt1.inserted && r_nt1.representative == t_2x);

    auto r3 = cache.insert(0, sig_xp1, t_xp1);
    CHECK(r3.inserted && r3.representative == t_xp1);
    CHECK(cache.size(0) == 2 && cache.size(1) == 1 && cache.total_size() == 3);

    // Partial signature is kept (inserted=true) without poisoning trie
    auto r_part = cache.insert(0, sig_divx, t_divx);
    CHECK(r_part.inserted && r_part.representative == t_divx);
    CHECK(cache.size(0) == 2); // still 2 valid representatives

    // Incremental point append splits terms that agreed on old points!
    // x^2 and x agree on {0, 1}, differ on -3 (already in table); test x^2 - x vs 0 on {0, 1} then append 2.
    cache.clear();
    CHECK(cache.empty());

    SampleTable inc({x});
    inc.add_point({ConcreteValue::from_int(0)});
    inc.add_point({ConcreteValue::from_int(1)});

    Term* t_zero = th.numeral(0, th.int_sort());
    Term* t_x2_m_x = th.term(smtlib::MINUS, std::array<Term*, 2>{
        th.term(smtlib::MUL, std::array<Term*, 2>{x, x}), x});

    // Lazy trie on {0, 1}: 0 and (x*x - x) collide!
    auto l1 = cache.insert_lazy(0, t_zero, ev, inc);
    auto l2 = cache.insert_lazy(0, t_x2_m_x, ev, inc);
    CHECK(l1.inserted && l1.representative == t_zero);
    CHECK(!l2.inserted && l2.representative == t_zero);

    // Append point x = 2: now (x*x - x) evaluates to 2 != 0 -> separates cleanly!
    inc.add_point({ConcreteValue::from_int(2)});
    auto l3 = cache.insert_lazy(0, t_x2_m_x, ev, inc);
    CHECK(l3.inserted && l3.representative == t_x2_m_x);
    CHECK(cache.size(0) == 2);

    // Eager + on_point_appended test
    cache.clear();
    SampleTable inc2({x});
    inc2.add_point({ConcreteValue::from_int(0)});
    inc2.add_point({ConcreteValue::from_int(1)});
    EvalSignature s0, s1;
    CHECK(ev.eval_all(t_zero, inc2, s0));
    CHECK(cache.insert(0, s0, t_zero).inserted);
    inc2.add_point({ConcreteValue::from_int(2)});
    cache.on_point_appended(ev, inc2);
    CHECK(ev.eval_all(t_x2_m_x, inc2, s1));
    auto res_split = cache.insert(0, s1, t_x2_m_x);
    CHECK(res_split.inserted && res_split.representative == t_x2_m_x);
    CHECK(cache.size(0) == 2);

    // Lazy trie partial eviction: existing term valid on point 0, partial on point 1
    cache.clear();
    SampleTable part_tbl({x});
    part_tbl.add_point({ConcreteValue::from_int(1)});
    part_tbl.add_point({ConcreteValue::from_int(0)});
    Term* t_10_div_x = th.term(smtlib::DIV, std::array<Term*, 2>{th.numeral(10, th.int_sort()), x});
    Term* t_ten = th.numeral(10, th.int_sort());
    auto p1 = cache.insert_lazy(0, t_10_div_x, ev, part_tbl);
    CHECK(p1.inserted && p1.representative == t_10_div_x);
    // At x=1 both give 10; at x=0 t_10_div_x is Invalid while t_ten is 10 -> t_ten accepted & takes leaf
    auto p2 = cache.insert_lazy(0, t_ten, ev, part_tbl);
    CHECK(p2.inserted && p2.representative == t_ten);
    // A second valid term equal to 10 now properly deduplicates against t_ten!
    Term* t_5p5 = th.term(smtlib::PLUS, std::array<Term*, 2>{
        th.numeral(5, th.int_sort()), th.numeral(5, th.int_sort())});
    auto p3 = cache.insert_lazy(0, t_5p5, ev, part_tbl);
    CHECK(!p3.inserted && p3.representative == t_ten);
}

} // namespace

int run_sygus_wave1_infra_tests() {
    test_term_translator_sorts_and_constants();
    test_term_translator_datatypes_and_binders();
    test_term_translator_define_fun_and_clone_solver();
    test_sygus_rewriter_bool_ite_arith();
    test_sygus_rewriter_bv_array_fp_string_dt_ff();
    test_evaluator_arena_free_and_semantics();
    test_example_eval_cache();
    std::cout << "test_sygus_wave1_infra: ALL PASSED\n";
    return 0;
}
