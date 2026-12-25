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
#include "sat/lrat_proof.hpp"
#include "sat/sat_solver_factory.hpp"
#include "smtlib2/helix_solver.hpp"
#include "smtlib2/smtlib2_parser.hpp"
#include "theory/bv/aig.hpp"
#include "theory/bv/bv_abstraction_lemmas.hpp"
#include "theory/bv/bv_inverter.hpp"
#include "theory/bv/bv_normalize.hpp"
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


static void test_bv_four_phases() {
    using namespace helix::bv;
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
#ifdef HELIX_HAS_CADICAL
    constexpr std::string_view kBvBackend = "cadical";
#else
    constexpr std::string_view kBvBackend = "auto";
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

#ifdef HELIX_HAS_CADICAL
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
        chk(bvt.solve(std::vector<Term*>{th->mk_distinct(std::array<Term*, 2>{na1, na2})}, {}, "auto") == BvResult::SAT, "nested arr ext");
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
        // (forall qx qy. (or (= qx y) (= qy x))) -> miniscopes to trivial universal falsehoods -> false
        Term* q_ms_false = th->quantified_formula(
            QuantifiedFormula::FORALL, std::array<TermVariable*, 2>{vx, vy},
            th->mk_or(th->mk_eq(vx, y), th->mk_eq(vy, x)));
        chk(qs.preprocess_for_test(q_ms_false) == th->false_term(), "Quant OR miniscoping trivial false");
        // (forall qx qy. (or (bvule qx y) (bvule qy x))) -> splits into independent 1-var foralls!
        FunctionSymbol* bvule_f = th->get_function(smtlib::BVULE, s2);
        Term* q_ms = th->quantified_formula(
            QuantifiedFormula::FORALL, std::array<TermVariable*, 2>{vx, vy},
            th->mk_or(th->term(bvule_f, vx, y), th->term(bvule_f, vy, x)));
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

void test_bv_merge_table() {
    using namespace helix::bv;
    auto chk = [](bool cond, const char* msg) {
        if (!cond) { std::cerr << "FAIL: " << msg << "\n"; std::exit(1); }
    };
    struct LocalSilentLog : LogProxy {
        void log(int, const std::string&) override {}
    } silent;
    constexpr const char* kBackend = "auto";

    // Unit test MergeTable union-find + push/pop
    {
        Theory th(Logics::value_of("QF_BV"));
        Sort* bv8 = th.get_bitvec_sort(8);
        Term* x = th.term(th.declare_fun("mx", {}, bv8));
        Term* y = th.term(th.declare_fun("my", {}, bv8));
        Term* z = th.term(th.declare_fun("mz", {}, bv8));
        MergeTable mt;
        chk(mt.merge(x, y, true), "merge x y");
        chk(mt.find(y) == x, "find y == x");
        chk(mt.are_merged(x, y), "are_merged x y");
        mt.push();
        chk(mt.merge(y, z, true), "merge y z");
        chk(mt.find(z) == x, "find z == x");
        chk(mt.merge_count() == 2, "merge_count == 2");
        mt.pop();
        chk(mt.find(y) == x, "find y after pop");
        chk(mt.find(z) == z, "find z after pop");
        chk(!mt.are_merged(x, z), "not merged x z after pop");
        chk(mt.merge_count() == 1, "merge_count == 1 after pop");
        mt.clear();
        chk(mt.empty(), "mt empty after clear");
    }

    // End-to-end incremental QF_BV solve verifying MergeTable sharing & pop isolation
    {
        Theory th(Logics::value_of("QF_BV"));
        Sort* bv8 = th.get_bitvec_sort(8);
        Sort* s2[2] = {bv8, bv8};
        Term* x = th.term(th.declare_fun("x", {}, bv8));
        Term* y = th.term(th.declare_fun("y", {}, bv8));
        Term* c3 = th.bitvec_const(BigInt(3), 8);
        Term* c5 = th.bitvec_const(BigInt(5), 8);
        Term* cf = th.bitvec_const(BigInt(15), 8);

        BvTheory bvt(th, silent);
        std::vector<Term*> asserts;
        std::vector<size_t> marks;
        std::vector<std::string> names;

        // Level 0: x > 3 (pass a per-call assumption so level 0 runs the bit-blaster and populates bv_cache_[x])
        Term* x_gt_2 = th.term(th.get_function(smtlib::BVUGT, s2), x, th.bitvec_const(BigInt(2), 8));
        asserts.push_back(th.term(th.get_function(smtlib::BVUGT, s2), x, c3));
        chk(bvt.solve(asserts, marks, names, std::vector<Term*>{x_gt_2}, kBackend, false, false) == BvResult::SAT, "lvl0 sat");

        // Level 1: (= x y) and y < 5 => merges fresh y -> encoded x, forces x = y = 4
        bvt.push();
        marks.push_back(asserts.size());
        asserts.push_back(th.mk_eq(x, y));
        asserts.push_back(th.term(th.get_function(smtlib::BVULT, s2), y, c5));
        chk(bvt.solve(asserts, marks, names, {}, kBackend, false, false) == BvResult::SAT, "lvl1 sat");
        chk(bvt.merge_table_count() >= 1, "merge_table_count >= 1");
        chk(bvt.evaluate(x) == bvt.evaluate(y), "eval x == eval y");
        chk(bvt.evaluate(x)->as_const()->as_bigint() == BigInt(4), "eval x == 4");

        // Still level 1: assuming (distinct x y) must be UNSAT
        Term* neq_xy = th.mk_not(th.mk_eq(x, y));
        chk(bvt.solve(asserts, marks, names, std::vector<Term*>{neq_xy}, kBackend, false, false) == BvResult::UNSAT,
            "lvl1 distinct x y unsat");

        // Pop level 1: y must be completely unmerged from x!
        bvt.pop(1);
        asserts.resize(marks.back());
        marks.pop_back();
        asserts.push_back(neq_xy);
        asserts.push_back(th.mk_eq(y, cf));
        chk(bvt.solve(asserts, marks, names, {}, kBackend, false, false) == BvResult::SAT, "post-pop sat");
        chk(bvt.evaluate(y)->as_const()->as_bigint() == BigInt(15), "post-pop y == 15");
        chk(bvt.evaluate(x)->as_const()->as_bigint() != BigInt(15), "post-pop x != 15");
    }
    std::cout << "[PASS] test_bv_merge_table\n";
}

void test_bv_array_model_and_lshr_regressions() {
    using namespace helix::bv;
    auto chk = [](bool cond, const char* msg) {
        if (!cond) { std::cerr << "FAIL: " << msg << "\n"; std::exit(1); }
    };
    struct LocalSilentLog : LogProxy {
        void log(int, const std::string&) override {}
    } silent;

    // 1. bvlshr(x, x) -> 0 and bvsmod(repeat(x), bvlshr(repeat(x), repeat(x))) -> repeat(x)
    {
        Theory th(Logics::value_of("QF_BV"));
        Sort* bv55 = th.get_bitvec_sort(55);
        Sort* bv275 = th.get_bitvec_sort(275);
        Sort* s2[2] = {bv275, bv275};
        Term* x = th.term(th.declare_fun("x", {}, bv55));
        std::string_view rep5[1] = {"5"};
        Term* rx = th.term(smtlib::REPEAT, rep5, nullptr, std::array<Term*, 1>{x});
        Term* sh = th.term(th.get_function(smtlib::BVLSHR, s2), rx, rx);
        Term* sm = th.term(th.get_function(smtlib::BVSMOD, s2), rx, sh);
        BvRewriter rw(th);
        chk(rw.rewrite(sh, {}) == th.bitvec_const(BigInt(0), 275), "bvlshr(x, x) -> 0");
        chk(rw.rewrite(sm, {}) == rx, "bvsmod(x, bvlshr(x, x)) -> x");
    }

    // 2. Extensional array equality + compound store structural evaluation (no stale opaque override)
    {
        Theory th(Logics::value_of("QF_ABV"));
        Sort* bv8 = th.get_bitvec_sort(8);
        Sort* arr_s = th.get_array_sort(bv8, th.bool_sort());
        Term* a = th.term(th.declare_fun("a", {}, arr_s));
        Term* i = th.term(th.declare_fun("i", {}, bv8));
        Term* j = th.term(th.declare_fun("j", {}, bv8));
        Term* sto_inner = th.term(th.get_store_fun(arr_s), a, th.bitvec_const(BigInt(0), 8), th.true_term());
        Term* sto_outer = th.term(th.get_store_fun(arr_s), sto_inner, i, th.true_term());
        Term* rd = th.term(th.get_select_fun(arr_s), sto_outer, th.bitvec_const(BigInt(0), 8));
        Term* eq_store_self = th.mk_eq(
            th.term(th.get_store_fun(arr_s), a, j, th.false_term()),
            a);

        BvTheory bvt(th, silent);
        std::vector<Term*> asserts = {
            th.mk_eq(i, th.bitvec_const(BigInt(5), 8)),
            rd,
            eq_store_self,
        };
        chk(bvt.solve(asserts, {}, "auto") == BvResult::SAT, "nested store sat");
        std::string err;
        chk(bvt.check_assertions(asserts, err), err.c_str());
        chk(bvt.evaluate(sto_inner) != th.term(th.get_const_array_fun(arr_s), th.false_term()),
            "inner store preserves index 0 -> true");
        chk(bvt.evaluate(rd) == th.true_term(), "outer select at 0 is true");
    }

    std::cout << "[PASS] test_bv_array_model_and_lshr_regressions\n";
}

void test_bv_ashr_core_routing_and_const_regressions() {
    using namespace helix::bv;
    auto chk = [](bool cond, const char* msg) {
        if (!cond) { std::cerr << "FAIL: " << msg << "\n"; std::exit(1); }
    };

    // 1. bvashr(x, x) -> x for w=1, repeat(w, msb(x)) for w>1, and folded constant values
    {
        Theory th(Logics::value_of("QF_BV"));
        BvRewriter rw(th);
        Sort* bv1 = th.get_bitvec_sort(1);
        Sort* bv1s[2] = {bv1, bv1};
        Term* b1 = th.term(th.declare_fun("b1", {}, bv1));
        chk(rw.rewrite(th.term(th.get_function(smtlib::BVASHR, bv1s), b1, b1), {}) == b1,
            "bvashr(b1, b1) -> b1");

        Sort* bv4 = th.get_bitvec_sort(4);
        Sort* bv4s[2] = {bv4, bv4};
        Term* c0 = th.bitvec_const(BigInt(0), 4);
        Term* c3 = th.bitvec_const(BigInt(3), 4);
        Term* c8 = th.bitvec_const(BigInt(8), 4);
        Term* c15 = th.bitvec_const(BigInt(15), 4);
        chk(rw.rewrite(th.term(th.get_function(smtlib::BVASHR, bv4s), c0, c0), {}) == c0, "bvashr 0 0");
        chk(rw.rewrite(th.term(th.get_function(smtlib::BVASHR, bv4s), c3, c3), {}) == c0, "bvashr 3 3");
        chk(rw.rewrite(th.term(th.get_function(smtlib::BVASHR, bv4s), c8, c8), {}) == c15, "bvashr 8 8");
        chk(rw.rewrite(th.term(th.get_function(smtlib::BVASHR, bv4s), c15, c15), {}) == c15, "bvashr 15 15");

        Sort* bv64 = th.get_bitvec_sort(64);
        Sort* bv64s[2] = {bv64, bv64};
        Term* x = th.term(th.declare_fun("x", {}, bv64));
        Term* sh = th.term(th.get_function(smtlib::BVASHR, bv64s), x, x);
        Term* rsh = rw.rewrite(sh, {});
        std::string_view ex63[2] = {"63", "63"};
        Term* msb = th.term(smtlib::EXTRACT, ex63, nullptr, std::array<Term*, 1>{x});
        std::string_view rep64[1] = {"64"};
        Term* expected = th.term(smtlib::REPEAT, rep64, nullptr, std::array<Term*, 1>{msb});
        chk(rsh == expected, "bvashr(x64, x64) -> repeat(64, extract[63:63](x64))");
    }

    // 2. Theory::bitvec_const uses Euclidean mod 2^w via mpz_fdiv_r_2exp
    {
        Theory th(Logics::value_of("QF_BV"));
        chk(th.bitvec_const(BigInt(0), 8)->as_const()->as_bigint() == BigInt(0), "bvconst 0");
        chk(th.bitvec_const(BigInt(255), 8)->as_const()->as_bigint() == BigInt(255), "bvconst 255");
        chk(th.bitvec_const(BigInt(256), 8)->as_const()->as_bigint() == BigInt(0), "bvconst 256");
        chk(th.bitvec_const(BigInt(-1), 8)->as_const()->as_bigint() == BigInt(255), "bvconst -1");
        chk(th.bitvec_const(BigInt(-256), 8)->as_const()->as_bigint() == BigInt(0), "bvconst -256");
        chk(th.bitvec_const(BigInt(-257), 8)->as_const()->as_bigint() == BigInt(255), "bvconst -257");
        chk(th.bitvec_const(BigInt(-1), 128)->as_const()->as_bigint() == BigInt::pow2(128) - BigInt(1),
            "bvconst 128-bit -1");
    }

    // 3. Quantified BV logic with :produce-unsat-cores routes QF assertions through BvTheory
    //    and replays cleanly to DPLLEngine if a quantified assertion is later pushed.
    {
        struct LocalSilentLog : LogProxy {
            void log(int, const std::string&) override {}
        } silent;
        OptionMap opts(silent);
        std::ostringstream out;
        HelixSolver solver(opts);
        SMTLIB2Parser parser(solver, opts, out);
        std::string smt = R"(
            (set-option :produce-unsat-cores true)
            (set-logic AUFBV)
            (declare-fun x () (_ BitVec 50))
            (declare-fun a () (Array (_ BitVec 50) (_ BitVec 50)))
            (push 1)
            (assert (! (= (bvand (bvxnor x x) x (bvsmod x x)) x (bvxnor x x)) :named c_bv))
            (assert (! (= (select a x) x) :named c_noise))
            (check-sat)
            (get-unsat-core)
            (pop 1)
            (push 1)
            (assert (! (forall ((q (_ BitVec 4))) (= q q)) :named c_q_true))
            (assert (! (distinct x x) :named c_false))
            (check-sat)
            (get-unsat-core)
            (pop 1)
        )";
        parser.parse_string(smt);
        std::string res = out.str();
        chk(res.find("unsat\n(c_bv)") != std::string::npos, "AUFBV core QF unsat core == (c_bv)");
        chk(res.find("unsat\n(c_false)") != std::string::npos, "AUFBV core quant replay core == (c_false)");
    }

    // 4. Uninterpreted-sort default_value must be canonical across repeated evaluations
    {
        struct LocalSilentLog : LogProxy {
            void log(int, const std::string&) override {}
        } silent;
        Theory th(Logics::value_of("QF_AUFBV"));
        Sort* s0 = th.get_sort(th.declare_sort("S0", 0), {}, {});
        Sort* bv8 = th.get_bitvec_sort(8);
        Sort* arr_s = th.get_array_sort(bv8, s0);
        Term* a = th.term(th.declare_fun("a", {}, arr_s));
        Term* x = th.term(th.declare_fun("x", {}, bv8));
        Sort* s3[3] = {arr_s, arr_s, arr_s};
        Term* eq_chain = th.term(th.get_function(smtlib::EQUALS, s3), std::array<Term*, 3>{a, a, a});
        Term* bv_ok = th.mk_eq(x, th.bitvec_const(BigInt(7), 8));
        BvTheory bvt(th, silent);
        std::vector<Term*> asserts = {eq_chain, bv_ok};
        chk(bvt.solve(asserts, {}, "auto") == BvResult::SAT, "S0 array reflexivity sat");
        std::string err;
        chk(bvt.check_assertions(asserts, err), err.c_str());
        chk(bvt.default_value_for(s0) == bvt.default_value_for(s0), "canonical default_value(S0)");
    }

    // 5. Nested array-of-array model tables must be built bottom-up by sort depth
    {
        struct LocalSilentLog : LogProxy {
            void log(int, const std::string&) override {}
        } silent;
        Theory th(Logics::value_of("QF_AUFBV"));
        Sort* s1 = th.get_sort(th.declare_sort("S1", 0), {}, {});
        Sort* bv8 = th.get_bitvec_sort(8);
        Sort* inner_s = th.get_array_sort(bv8, s1);
        Sort* outer_s = th.get_array_sort(bv8, inner_s);
        Term* a = th.term(th.declare_fun("a", {}, outer_s));
        Term* b = th.term(th.declare_fun("b", {}, inner_s));
        Term* c = th.term(th.declare_fun("c", {}, inner_s));
        Term* i = th.term(th.declare_fun("i", {}, bv8));
        Term* j = th.term(th.declare_fun("j", {}, bv8));
        Term* s_b = th.term(th.get_store_fun(outer_s), a, i, b);
        Term* b_j_c = th.term(th.get_store_fun(inner_s), b, j, th.term(th.get_select_fun(inner_s), c, j));
        Term* s_bjc = th.term(th.get_store_fun(outer_s), s_b, i, b_j_c);
        Term* c_ne_b = th.mk_not(th.mk_eq(th.term(th.get_select_fun(inner_s), c, j),
                                          th.term(th.get_select_fun(inner_s), c, i)));
        BvTheory bvt(th, silent);
        std::vector<Term*> asserts = {
            th.mk_eq(s_b, s_bjc),
            c_ne_b,
            th.mk_not(th.mk_eq(i, j)),
        };
        chk(bvt.solve(asserts, {}, "auto") == BvResult::SAT, "nested array-of-array sat");
        std::string err;
        chk(bvt.check_assertions(asserts, err), err.c_str());
    }

    // 6. Array variable equated to a single store(base, idx, val) must materialize idx -> val in its model
    {
        struct LocalSilentLog : LogProxy {
            void log(int, const std::string&) override {}
        } silent;
        Theory th(Logics::value_of("QF_ABV"));
        Sort* bv29 = th.get_bitvec_sort(29);
        Sort* bv8 = th.get_bitvec_sort(8);
        Sort* arr_s = th.get_array_sort(bv29, bv8);
        Term* a0 = th.term(th.declare_fun("a0", {}, arr_s));
        Term* a2 = th.term(th.declare_fun("a2", {}, arr_s));
        Term* idx = th.term(th.declare_fun("idx", {}, bv29));
        Term* sto = th.term(th.get_store_fun(arr_s), a0, idx, th.bitvec_const(BigInt(0x66), 8));
        Sort* s4[4] = {arr_s, arr_s, arr_s, arr_s};
        Term* eq4 = th.term(th.get_function(smtlib::EQUALS, s4), std::array<Term*, 4>{a2, sto, a2, a2});
        BvTheory bvt(th, silent);
        std::vector<Term*> asserts = {eq4};
        chk(bvt.solve(asserts, {}, "auto") == BvResult::SAT, "var == single store sat");
        std::string err;
        chk(bvt.check_assertions(asserts, err), err.c_str());
    }

    // 7. Closed symbols inside `let` bodies must still hit global caches/model maps during evaluation and encoding
    {
        struct CaptureErrLog : LogProxy {
            std::string errs;
            void log(int level, const std::string& msg) override {
                if (level >= 3 || msg.find("ERROR") != std::string::npos || msg.find("failed") != std::string::npos) {
                    errs += msg + "\n";
                }
            }
        } log;
        OptionMap opts(log);
        std::ostringstream out;
        HelixSolver solver(opts);
        SMTLIB2Parser parser(solver, opts, out);
        std::string smt = R"(
            (set-option :produce-models true)
            (set-option :model-check-mode true)
            (set-logic QF_BV)
            (declare-const b1 Bool)
            (declare-const x16 (_ BitVec 16))
            (declare-const x32 (_ BitVec 32))
            (declare-const x128 (_ BitVec 128))
            (assert (let ((lb b1)) b1))
            (assert (bvnego (let ((lv6 (let ((lv7 x128)) x16))) lv6)))
            (assert (let ((lb15 (bvule (_ bv15 5) (_ bv16 5)))) (= x32 (_ bv1758694821 32))))
            (assert (let ((s (_ bv1 8))) (let ((s (bvadd s (_ bv1 8)))) (= s (_ bv2 8)))))
            (check-sat)
            (push 1)
            (assert (let ((lb false)) (not b1)))
            (check-sat)
            (pop 1)
        )";
        parser.parse_string(smt);
        std::string res = out.str();
        chk(log.errs.empty(), log.errs.c_str());
        chk(res.find("sat\n") != std::string::npos, "let closed-symbol sat");
        chk(res.find("unsat\n") != std::string::npos, "let closed-symbol unsat");
    }

    // 8. 1-bit signed bvsmulo: #b1 is -1, so (-1) * (-1) overflows [-1, 0]
    {
        Theory th(Logics::value_of("QF_BV"));
        BvRewriter rw(th);
        Sort* bv1 = th.get_bitvec_sort(1);
        Sort* s1[2] = {bv1, bv1};
        Term* x1 = th.term(th.declare_fun("x1", {}, bv1));
        Term* b1 = th.bitvec_const(BigInt(1), 1);
        Term* b0 = th.bitvec_const(BigInt(0), 1);
        Term* sm1 = th.term(th.get_function(smtlib::BVSMULO, s1), x1, b1);
        chk(rw.rewrite(sm1, {}) != th.false_term(), "bvsmulo(x1, #b1) must not fold to false");
        chk(rw.rewrite(th.term(th.get_function(smtlib::BVSMULO, s1), b1, b1), {}) == th.true_term(),
            "bvsmulo(#b1, #b1) == true");
        chk(rw.rewrite(th.term(th.get_function(smtlib::BVSMULO, s1), b1, b0), {}) == th.false_term(),
            "bvsmulo(#b1, #b0) == false");
        struct LocalSilentLog : LogProxy {
            void log(int, const std::string&) override {}
        } silent;
        BvTheory bvt(th, silent);
        std::vector<Term*> asserts = {sm1};
        chk(bvt.solve(asserts, {}, "auto") == BvResult::SAT, "bvsmulo(x1, #b1) sat");
        chk(bvt.evaluate(x1) == b1, "bvsmulo(x1, #b1) forces x1 == #b1");
        std::string err;
        chk(bvt.check_assertions(asserts, err), err.c_str());

        Sort* bv2 = th.get_bitvec_sort(2);
        Sort* s2[2] = {bv2, bv2};
        Term* x2 = th.term(th.declare_fun("x2", {}, bv2));
        chk(rw.rewrite(th.term(th.get_function(smtlib::BVSMULO, s2), x2, th.bitvec_const(BigInt(1), 2)), {}) ==
                th.false_term(),
            "bvsmulo(x2, #b01) folds to false");
    }

    // 9. get-model must include symbols referenced only inside elided substitution RHSes
    {
        struct CaptureErrLog : LogProxy {
            std::string errs;
            void log(int level, const std::string& msg) override {
                if (level <= 1) errs += msg + "\n";
            }
        } log;
        OptionMap opts(log);
        std::ostringstream out;
        HelixSolver solver(opts);
        SMTLIB2Parser parser(solver, opts, out);
        std::string smt = R"(
            (set-option :produce-models true)
            (set-option :model-check-mode true)
            (set-logic QF_AUFBV)
            (declare-const a (_ BitVec 24))
            (declare-const b (_ BitVec 24))
            (declare-const x (_ BitVec 1))
            (declare-const y (_ BitVec 1))
            (declare-const arr (Array (_ BitVec 32) (_ BitVec 1)))
            (declare-fun f ((_ BitVec 1)) (_ BitVec 1))
            (assert (= a b))
            (assert (= ((as const (Array (_ BitVec 32) (_ BitVec 1))) x) arr))
            (assert (= y (f x)))
            (check-sat)
            (get-model)
        )";
        parser.parse_string(smt);
        std::string res = out.str();
        chk(log.errs.empty(), log.errs.c_str());
        chk(res.find("sat\n") != std::string::npos, "elided subst get-model sat");
        for (const char* name : {"(define-fun a ", "(define-fun b ", "(define-fun x ",
                                 "(define-fun y ", "(define-fun arr ", "(define-fun f "}) {
            chk(res.find(name) != std::string::npos, name);
        }
    }

    // 10. Local search & preproc_implied must not leak stale AIG caches across push/pop
    {
        struct CaptureErrLog : LogProxy {
            std::string errs;
            void log(int level, const std::string& msg) override {
                if (level <= 1) errs += msg + "\n";
            }
        } log;
        OptionMap opts(log);
        std::ostringstream out;
        HelixSolver solver(opts);
        SMTLIB2Parser parser(solver, opts, out);
        std::string smt = R"(
            (set-option :produce-models true)
            (set-option :model-check-mode true)
            (set-logic QF_BV)
            (declare-fun v0 () Bool)
            (declare-fun w0 () Bool)
            (declare-fun x () (_ BitVec 4))
            (push 1)
            (assert (not v0))
            (check-sat)
            (pop 1)
            (assert v0)
            (check-sat)
            (assert (not (not (xor v0 (not v0)))))
            (check-sat)
            (reset-assertions)
            (push 1)
            (assert (not v0))
            (check-sat)
            (pop 1)
            (assert (and v0 w0))
            (check-sat)
            (assert (not (not (xor v0 (not v0)))))
            (check-sat)
            (reset-assertions)
            (push 1)
            (assert (= x #x0))
            (check-sat)
            (pop 1)
            (assert (= x #x1))
            (check-sat)
            (assert (= (bvadd x #x0) #x1))
            (check-sat)
        )";
        parser.parse_string(smt);
        chk(log.errs.empty(), log.errs.c_str());
    }

    // 11. Nested store-over-const inside outer array self-store retains inner const default
    {
        struct CaptureErrLog : LogProxy {
            std::string errs;
            void log(int level, const std::string& msg) override {
                if (level <= 1) errs += msg + "\n";
            }
        } log;
        OptionMap opts(log);
        std::ostringstream out;
        HelixSolver solver(opts);
        SMTLIB2Parser parser(solver, opts, out);
        std::string smt = R"(
            (set-option :produce-models true)
            (set-option :model-check-mode true)
            (set-logic QF_AUFBV)
            (declare-const b1 Bool)
            (declare-const x5 (_ BitVec 5))
            (declare-const x6 (_ BitVec 6))
            (declare-const a7 (Array (_ BitVec 6) (Array (_ BitVec 6) (_ BitVec 5))))
            (assert (= (store a7 (ite b1 (_ bv46 6) x6)
                              (store ((as const (Array (_ BitVec 6) (_ BitVec 5))) #b00001) #b000001 x5))
                       a7))
            (assert b1)
            (assert (= x5 (_ bv16 5)))
            (check-sat)
            (get-model)
        )";
        parser.parse_string(smt);
        chk(log.errs.empty(), log.errs.c_str());
        chk(out.str().find("sat\n") != std::string::npos, "store-over-const nested sat");
    }

    // 12. Backward propagation across `(= (const d) (store a i d))` (including `distinct a (const d)`)
    {
        struct CaptureErrLog : LogProxy {
            std::string errs;
            void log(int level, const std::string& msg) override {
                if (level <= 1) errs += msg + "\n";
            }
        } log;
        OptionMap opts(log);
        std::ostringstream out;
        HelixSolver solver(opts);
        SMTLIB2Parser parser(solver, opts, out);
        std::string smt = R"(
            (set-option :produce-models true)
            (set-option :model-check-mode true)
            (set-logic QF_ABV)
            (declare-const b2 Bool)
            (declare-const a7 (Array (_ BitVec 4) Bool))
            (assert b2)
            (assert (= ((as const (Array (_ BitVec 4) Bool)) b2) (store a7 #b1111 b2)))
            (check-sat)
            (push 1)
            (assert (distinct a7 ((as const (Array (_ BitVec 4) Bool)) b2)))
            (check-sat)
            (pop 1)
        )";
        parser.parse_string(smt);
        chk(log.errs.empty(), log.errs.c_str());
        chk(out.str().find("sat\n") != std::string::npos, "backward const-store sat");
    }

    // 13. Disambiguate colliding non-exact array classes passed to Boolean UF
    {
        struct CaptureErrLog : LogProxy {
            std::string errs;
            void log(int level, const std::string& msg) override {
                if (level <= 1) errs += msg + "\n";
            }
        } log;
        OptionMap opts(log);
        std::ostringstream out;
        HelixSolver solver(opts);
        SMTLIB2Parser parser(solver, opts, out);
        std::string smt = R"(
            (set-option :produce-models true)
            (set-option :model-check-mode true)
            (set-logic QF_AUFBV)
            (declare-const b1 Bool)
            (declare-const a8 (Array (_ BitVec 12) (_ BitVec 2)))
            (declare-const a9 (Array (_ BitVec 12) (_ BitVec 2)))
            (declare-const a10 (Array (_ BitVec 12) (_ BitVec 2)))
            (declare-fun f11 ((Array (_ BitVec 12) (_ BitVec 2)) Bool Bool) Bool)
            (assert (f11 a10 (xor false b1) true))
            (assert (xor (f11 a9 false (f11 a8 b1 b1)) true (f11 a9 b1 b1)))
            (assert b1)
            (check-sat)
            (get-model)
        )";
        parser.parse_string(smt);
        chk(log.errs.empty(), log.errs.c_str());
        chk(out.str().find("sat\n") != std::string::npos, "array UF disambiguation sat");
    }

    // 14. Array extensional congruence inside UF args and array-indexed selects
    {
        auto run_smt = [&chk](const char* smt) {
            struct CaptureErrLog : LogProxy {
                std::string errs;
                void log(int level, const std::string& msg) override {
                    if (level <= 1) errs += msg + "\n";
                }
            } log;
            OptionMap opts(log);
            std::ostringstream out;
            HelixSolver solver(opts);
            SMTLIB2Parser parser(solver, opts, out);
            parser.parse_string(smt);
            chk(log.errs.empty(), log.errs.c_str());
            return out.str();
        };
        // Redundant store passed to UF
        chk(run_smt(R"(
            (set-logic QF_AUFBV)
            (declare-const x (_ BitVec 33))
            (declare-const a (Array (_ BitVec 33) Bool))
            (declare-fun f ((Array (_ BitVec 33) Bool)) (_ BitVec 33))
            (assert (select a x))
            (assert (= (f a) x))
            (assert (bvult x (f (store a x true))))
            (check-sat)
        )").find("unsat\n") != std::string::npos, "redundant store UF unsat");
        // Commuting stores passed to UF
        chk(run_smt(R"(
            (set-logic QF_AUFBV)
            (declare-const a (Array (_ BitVec 4) (_ BitVec 4)))
            (declare-fun f ((Array (_ BitVec 4) (_ BitVec 4))) Bool)
            (assert (f (store (store a #x0 #x1) #x1 #x2)))
            (assert (not (f (store (store a #x1 #x2) #x0 #x1))))
            (check-sat)
        )").find("unsat\n") != std::string::npos, "commuting stores UF unsat");
        // Redundant store used as index of an outer array
        chk(run_smt(R"(
            (set-logic QF_ABV)
            (declare-const x (_ BitVec 8))
            (declare-const a (Array (_ BitVec 8) Bool))
            (declare-const outer (Array (Array (_ BitVec 8) Bool) Bool))
            (assert (select a x))
            (assert (select outer a))
            (assert (not (select outer (store a x true))))
            (check-sat)
        )").find("unsat\n") != std::string::npos, "redundant store array-index unsat");
        // 1-bit domain arrays extensionally equal by reads passed to UF
        chk(run_smt(R"(
            (set-logic QF_AUFBV)
            (declare-const a (Array (_ BitVec 1) Bool))
            (declare-const b (Array (_ BitVec 1) Bool))
            (declare-fun f ((Array (_ BitVec 1) Bool)) Bool)
            (assert (= (select a #b0) (select b #b0)))
            (assert (= (select a #b1) (select b #b1)))
            (assert (f a))
            (assert (not (f b)))
            (check-sat)
        )").find("unsat\n") != std::string::npos, "1-bit extensional UF unsat");
    }

    // 15. Opaque ITE with AIG-constant condition must not leave orphan entry in opaque_terms_
    {
        struct CaptureErrLog : LogProxy {
            std::string errs;
            void log(int level, const std::string& msg) override {
                if (level <= 1) errs += msg + "\n";
            }
        } log;
        OptionMap opts(log);
        std::ostringstream out;
        HelixSolver solver(opts);
        SMTLIB2Parser parser(solver, opts, out);
        std::string smt = R"(
            (set-option :produce-models true)
            (set-option :model-check-mode true)
            (set-logic QF_ABV)
            (declare-sort U0 0)
            (declare-const u1 U0)
            (declare-const u2 U0)
            (declare-const x9 (_ BitVec 9))
            (declare-const a9 (Array (_ BitVec 9) U0))
            (declare-const a11 (Array (_ BitVec 32) Bool))
            (declare-const a12 (Array (_ BitVec 32) Bool))
            (assert (= (ite (bvsgt x9 #b011111111) (select a9 x9) u2)
                       (ite (distinct a11 a12) u1 (ite true u2 u1))))
            (check-sat)
            (get-value ((ite (bvsgt x9 #b011111111) (select a9 x9) u2) u2))
        )";
        parser.parse_string(smt);
        chk(log.errs.empty(), log.errs.c_str());
        chk(out.str().find("sat\n") != std::string::npos, "opaque constant-cond ITE sat");
    }

    // 16. UF/select args simplified by canonicalize_opaque() must rebuild `can` even when env is empty
    {
        struct CaptureErrLog : LogProxy {
            std::string errs;
            void log(int level, const std::string& msg) override {
                if (level <= 1) errs += msg + "\n";
            }
        } log;
        OptionMap opts(log);
        std::ostringstream out;
        HelixSolver solver(opts);
        SMTLIB2Parser parser(solver, opts, out);
        std::string smt = R"(
            (set-option :produce-models true)
            (set-option :model-check-mode true)
            (set-logic QF_AUFBV)
            (declare-const x9 (_ BitVec 9))
            (declare-const y9 (_ BitVec 9))
            (declare-const a7 (Array (_ BitVec 9) Bool))
            (declare-const a8 (Array (_ BitVec 9) Bool))
            (declare-const a9 (Array (_ BitVec 9) Bool))
            (declare-fun f11 ((_ BitVec 9) (Array (_ BitVec 9) Bool) (_ BitVec 9)) Bool)
            (declare-fun fbv ((Array (_ BitVec 9) Bool)) (_ BitVec 9))
            (assert (f11 x9 a7 y9))
            (assert (f11 (bvsrem y9 (bvshl x9 y9)) (ite (bvslt y9 #b100000000) a9 a8) #b111111111))
            (assert (= (fbv (ite (bvslt x9 #b100000000) a9 a8)) (fbv a7)))
            (assert (select (ite (bvslt x9 #b100000000) a9 a8) x9))
            (check-sat)
        )";
        parser.parse_string(smt);
        chk(log.errs.empty(), log.errs.c_str());
        chk(out.str().find("sat\n") != std::string::npos, "canonicalized opaque UF/select args sat");
    }

    // 17. Array-indexed-by-array collision detection evaluates store/const/ite structurally
    {
        struct CaptureErrLog : LogProxy {
            std::string errs;
            void log(int level, const std::string& msg) override {
                if (level <= 1) errs += msg + "\n";
            }
        } log;
        OptionMap opts(log);
        std::ostringstream out;
        HelixSolver solver(opts);
        SMTLIB2Parser parser(solver, opts, out);
        std::string smt = R"(
            (set-option :sat-solver auto)
            (set-option :produce-models true)
            (set-option :model-check-mode true)
            (set-logic QF_AUFBV)
            (declare-const b1 Bool)
            (declare-const b2 Bool)
            (declare-const x2_3 (_ BitVec 2))
            (declare-const x2_4 (_ BitVec 2))
            (declare-const x4_5 (_ BitVec 4))
            (declare-const x1_7 (_ BitVec 1))
            (declare-const x1_8 (_ BitVec 1))
            (declare-const a9 (Array (_ BitVec 2) (Array (_ BitVec 4) Bool)))
            (declare-const a10 (Array (_ BitVec 2) (Array (_ BitVec 4) Bool)))
            (declare-const a11 (Array (Array (_ BitVec 2) (Array (_ BitVec 4) Bool)) (_ BitVec 1)))
            (declare-fun f16 ((_ BitVec 2)) (_ BitVec 1))
            (assert (distinct (store (store a11 a10 x1_7) a10 x1_8) (store (store a11 a9 x1_8) a10 x1_7)))
            (assert b2)
            (assert (bvslt (f16 ((_ extract 2 1) x4_5))
                           (select a11 (store (store a9 x2_3 ((as const (Array (_ BitVec 4) Bool)) b2))
                                              x2_4 ((as const (Array (_ BitVec 4) Bool)) b1)))))
            (check-sat)
        )";
        parser.parse_string(smt);
        chk(log.errs.empty(), log.errs.c_str());
        chk(out.str().find("sat\n") != std::string::npos, "array-indexed store collision sat");
    }

    // 18. Do not elide substitution assertion after prior push/pop cached AIG literals
    {
        struct CaptureErrLog : LogProxy {
            std::string errs;
            void log(int level, const std::string& msg) override {
                if (level <= 1) errs += msg + "\n";
            }
        } log;
        OptionMap opts(log);
        std::ostringstream out;
        HelixSolver solver(opts);
        SMTLIB2Parser parser(solver, opts, out);
        std::string smt = R"(
            (set-option :produce-models true)
            (set-option :model-check-mode true)
            (set-logic QF_UFBV)
            (declare-fun v0 () Bool)
            (declare-fun v1 () Bool)
            (declare-fun v2 () Bool)
            (declare-fun x () (_ BitVec 4))
            (push 1)
            (assert (not v2))
            (check-sat)
            (pop 1)
            (assert (= (not v0) v2))
            (assert (=> (= (not v0) v2) (not v0)))
            (check-sat)
            (assert (=> (distinct v1 v2) v2))
            (push 1)
            (assert v1)
            (check-sat)
            (pop 1)
        )";
        parser.parse_string(smt);
        chk(log.errs.empty(), log.errs.c_str());
        chk(out.str().find("sat\n") != std::string::npos, "post-pop subst elision sat");
    }

    // 18b. Array-indexed store collision across equal compound store terms
    {
        struct CaptureErrLog : LogProxy {
            std::string errs;
            void log(int level, const std::string& msg) override {
                if (level <= 1) errs += msg + "\n";
            }
        } log;
        OptionMap opts(log);
        std::ostringstream out;
        HelixSolver solver(opts);
        SMTLIB2Parser parser(solver, opts, out);
        std::string smt = R"(
            (set-option :sat-solver auto)
            (set-option :produce-models true)
            (set-option :model-check-mode true)
            (set-logic QF_AUFBV)
            (declare-const b1 Bool)
            (declare-const x2_3 (_ BitVec 2))
            (declare-const x8_4 (_ BitVec 8))
            (declare-const x8_5 (_ BitVec 8))
            (declare-const a6 (Array (_ BitVec 8) (_ BitVec 8)))
            (declare-const a8 (Array (_ BitVec 8) (_ BitVec 8)))
            (declare-const a10 (Array (Array (_ BitVec 8) (_ BitVec 8)) (_ BitVec 2)))
            (declare-const a11 (Array (Array (_ BitVec 8) (_ BitVec 8)) (_ BitVec 2)))
            (assert (= b1 (bvsgt (bvsrem #x00 x8_4) (select a8 x8_5)) (bvugt x8_4 x8_4)))
            (assert (= (store (store a10 a6 (_ bv0 2)) a6 #b01)
                       (store (store (store a11 a8 x2_3) a8 x2_3) (store a6 x8_4 x8_4) x2_3)))
            (check-sat)
        )";
        parser.parse_string(smt);
        chk(log.errs.empty(), log.errs.c_str());
        chk(out.str().find("sat\n") != std::string::npos, "equal compound store array-index collision sat");
    }

    // 18c. Canonical array store order and extensional UF table lookup
    {
        struct CaptureErrLog : LogProxy {
            std::string errs;
            void log(int level, const std::string& msg) override {
                if (level <= 1) errs += msg + "\n";
            }
        } log;
        OptionMap opts(log);
        std::ostringstream out;
        HelixSolver solver(opts);
        SMTLIB2Parser parser(solver, opts, out);
        std::string smt = R"(
            (set-option :sat-solver auto)
            (set-option :produce-models true)
            (set-option :model-check-mode true)
            (set-logic QF_AUFBV)
            (declare-const b1 Bool)
            (declare-const b2 Bool)
            (declare-const b3 Bool)
            (declare-const x1_4 (_ BitVec 1))
            (declare-const x2_5 (_ BitVec 2))
            (declare-const a6 (Array (_ BitVec 2) (_ BitVec 2)))
            (declare-const a7 (Array (_ BitVec 2) (_ BitVec 2)))
            (declare-const a8 (Array (_ BitVec 2) (_ BitVec 2)))
            (declare-const a9 (Array (_ BitVec 2) Bool))
            (declare-const a10 (Array (_ BitVec 2) Bool))
            (declare-const a11 (Array (_ BitVec 2) Bool))
            (declare-fun f13 ((Array (_ BitVec 2) (_ BitVec 2)) Bool (Array (_ BitVec 2) Bool)) Bool)
            (assert (f13 a6 (distinct (store (store a10 #b11 true) (_ bv2 2) b1) (store (store a9 #b11 b2) x2_5 b3)) (store a9 #b00 (select a9 #b00))))
            (assert (not (bvugt (_ bv1 1) x1_4)))
            (assert (distinct (bvxnor (ite b2 x2_5 x2_5) (select a7 x2_5)) (bvmul x2_5 x2_5)))
            (assert (f13 (store a8 x2_5 (select a8 x2_5)) b3 a10))
            (assert (f13 (store a8 #b11 x2_5) (not b2) (store (store a11 x2_5 b1) (_ bv1 2) b2)))
            (assert b1)
            (check-sat)
        )";
        parser.parse_string(smt);
        chk(log.errs.empty(), log.errs.c_str());
        chk(out.str().find("sat\n") != std::string::npos, "canonical array store UF lookup sat");
    }

    // 18d. Const arrays linked bidirectionally through shared base array stores (unsat)
    {
        struct CaptureErrLog : LogProxy {
            std::string errs;
            void log(int level, const std::string& msg) override {
                if (level <= 1) errs += msg + "\n";
            }
        } log;
        OptionMap opts(log);
        std::ostringstream out;
        HelixSolver solver(opts);
        SMTLIB2Parser parser(solver, opts, out);
        std::string smt = R"(
            (set-logic QF_ABV)
            (declare-const a7 (Array (_ BitVec 4) Bool))
            (declare-const b1 Bool)
            (declare-const b2 Bool)
            (declare-const b3 Bool)
            (assert (= (store a7 #x0 b3) ((as const (Array (_ BitVec 4) Bool)) true)))
            (assert (= (store (store a7 #x1 b2) #x0 (bvsgt #x8 #x0))
                       ((as const (Array (_ BitVec 4) Bool)) (ite true b1 b3))
                       (store (store a7 #x1 b2) #x0 (bvsgt #x8 #x0))))
            (check-sat)
        )";
        parser.parse_string(smt);
        chk(log.errs.empty(), log.errs.c_str());
        chk(out.str().find("unsat\n") != std::string::npos, "bidirectional store-const chain unsat");
    }
    {
        struct CaptureErrLog : LogProxy {
            std::string errs;
            void log(int level, const std::string& msg) override {
                if (level <= 1) errs += msg + "\n";
            }
        } log;
        OptionMap opts(log);
        std::ostringstream out;
        HelixSolver solver(opts);
        SMTLIB2Parser parser(solver, opts, out);
        std::string smt = R"(
            (set-logic AUFBV)
            (declare-const b1 Bool)
            (declare-const b2 Bool)
            (declare-const b3 Bool)
            (declare-const x2_4 (_ BitVec 2))
            (declare-const a7 (Array (_ BitVec 4) Bool))
            (assert (bvsle #x1 (bvsmod #x7 #x0)))
            (assert (not (bvslt (bvneg x2_4) (bvnand x2_4 x2_4))))
            (assert (= #b00 x2_4))
            (assert (exists ((q9 (_ BitVec 4)) (q10 (Array (_ BitVec 4) Bool)))
                      (= (store a7 #x0 b3) ((as const (Array (_ BitVec 4) Bool)) true))))
            (assert (= (store (store a7 #x1 b2) #x0 (bvsgt #x8 #x0))
                       ((as const (Array (_ BitVec 4) Bool)) (ite true b1 b3))
                       (store (store a7 #x1 b2) #x0 (bvsgt #x8 #x0))))
            (check-sat)
        )";
        parser.parse_string(smt);
        chk(log.errs.empty(), log.errs.c_str());
        chk(out.str().find("unsat\n") != std::string::npos, "AUFBV bidirectional store-const chain unsat");
    }
    {
        struct CaptureErrLog : LogProxy {
            std::string errs;
            void log(int level, const std::string& msg) override {
                if (level <= 1) errs += msg + "\n";
            }
        } log;
        OptionMap opts(log);
        std::ostringstream out;
        HelixSolver solver(opts);
        SMTLIB2Parser parser(solver, opts, out);
        std::string smt = R"(
            (set-option :produce-models true)
            (set-option :model-check-mode true)
            (set-logic AUFBV)
            (declare-const a (Array (_ BitVec 4) Bool))
            (declare-const b Bool)
            (assert (exists ((q (_ BitVec 4))) (= (select a #x0) b)))
            (assert (forall ((x (_ BitVec 4))) (= x x)))
            (assert (and (= b true) (= (select a #x0) b)))
            (check-sat)
        )";
        parser.parse_string(smt);
        chk(log.errs.empty(), log.errs.c_str());
        chk(out.str().find("sat\n") != std::string::npos, "AUFBV model-check-mode ground and vacuous exists sat");
    }

    // 19. Nested quantified-array scalarization with cross-var index dependency (ABV)
    {
        struct CaptureErrLog : LogProxy {
            std::string errs;
            void log(int level, const std::string& msg) override {
                if (level <= 1) errs += msg + "\n";
            }
        } log;
        OptionMap opts(log);
        std::ostringstream out;
        HelixSolver solver(opts);
        SMTLIB2Parser parser(solver, opts, out);
        std::string smt = R"(
            (set-logic ABV)
            (declare-fun x12 () (_ BitVec 64))
            (declare-fun x6 () (_ BitVec 64))
            (declare-fun x10 () (_ BitVec 64))
            (declare-fun x4 () (Array (_ BitVec 64) (Array (_ BitVec 64) (_ BitVec 64))))
            (declare-fun x5 () (Array (_ BitVec 64) (Array (_ BitVec 64) (_ BitVec 64))))
            (declare-fun x11 () (Array (_ BitVec 64) (Array (_ BitVec 64) (_ BitVec 32))))
            (assert (forall ((x2 (Array (_ BitVec 64) (_ BitVec 64)))
                             (x3 (Array (_ BitVec 64) (_ BitVec 32)))
                             (x9 (Array (_ BitVec 64) (_ BitVec 64))))
              (= (_ bv1 32)
                 (select (select (store x11 x12 x3)
                                 (select (select (store x5 x12 x2) x10) x6))
                         (bvadd (_ bv8 64)
                                (select (select (store x4 x12 x9) x10) x6))))))
            (check-sat)
        )";
        parser.parse_string(smt);
        chk(log.errs.empty(), log.errs.c_str());
        chk(out.str().find("sat\n") != std::string::npos, "nested quant array scalarization sat");
    }

    // 20. Quantified array store-DER and partial-var ite miniscoping
    {
        struct CaptureErrLog : LogProxy {
            std::string errs;
            void log(int level, const std::string& msg) override {
                if (level <= 1) errs += msg + "\n";
            }
        } log;
        OptionMap opts(log);
        std::ostringstream out;
        HelixSolver solver(opts);
        SMTLIB2Parser parser(solver, opts, out);
        std::string smt = R"(
            (set-logic ABV)
            (declare-fun target () (Array (_ BitVec 8) (Array (_ BitVec 8) (_ BitVec 8))))
            (declare-fun base () (Array (_ BitVec 8) (Array (_ BitVec 8) (_ BitVec 8))))
            (declare-fun k () (_ BitVec 8))
            (declare-fun j () (_ BitVec 8))
            (assert (forall ((a (Array (_ BitVec 8) (_ BitVec 8))) (y (_ BitVec 8)))
              (or (not (= target (store base k a)))
                  (ite (= y k)
                       (= (select a j) (_ bv5 8))
                       (= (select (select target k) j) (_ bv5 8))))))
            (assert (not (= (select (select target k) j) (_ bv5 8))))
            (check-sat)
        )";
        parser.parse_string(smt);
        chk(log.errs.empty(), log.errs.c_str());
        chk(out.str().find("sat\n") != std::string::npos, "quant array store-DER sat");
    }

    // 21. Trivial universal falsehood with distinct
    {
        struct CaptureErrLog : LogProxy {
            std::string errs;
            void log(int level, const std::string& msg) override {
                if (level <= 1) errs += msg + "\n";
            }
        } log;
        OptionMap opts(log);
        std::ostringstream out;
        HelixSolver solver(opts);
        SMTLIB2Parser parser(solver, opts, out);
        std::string smt = R"(
            (set-logic BV)
            (declare-fun c () (_ BitVec 8))
            (assert (forall ((x (_ BitVec 8))) (distinct x c)))
            (check-sat)
        )";
        parser.parse_string(smt);
        chk(log.errs.empty(), log.errs.c_str());
        chk(out.str().find("unsat\n") != std::string::npos, "quant distinct trivial unsat");
    }

    // 22. Wide BV lazy abstraction: SAT model check across mul/udiv/urem/sdiv/srem/smod (forcing blast)
    {
        struct CaptureErrLog : LogProxy {
            std::string errs;
            void log(int level, const std::string& msg) override {
                if (level <= 1) errs += msg + "\n";
            }
        } log;
        OptionMap opts(log);
        std::ostringstream out;
        HelixSolver solver(opts);
        SMTLIB2Parser parser(solver, opts, out);
        std::string smt = R"(
            (set-option :produce-models true)
            (set-option :model-check-mode true)
            (set-logic QF_BV)
            (declare-fun a () (_ BitVec 64))
            (declare-fun b () (_ BitVec 64))
            (assert (bvugt a (_ bv100 64)))
            (assert (bvugt b (_ bv100 64)))
            (assert (= (bvmul a b) (_ bv11021 64)))
            (assert (= (bvudiv (bvmul a b) b) a))
            (assert (= (bvurem a b) a))
            (assert (= (bvsdiv a (_ bv0 64)) (_ bv18446744073709551615 64)))
            (assert (= (bvsrem (bvneg a) (_ bv7 64)) (bvneg (bvurem a (_ bv7 64)))))
            (assert (= (bvsmod (bvneg (_ bv10 64)) (_ bv7 64)) (_ bv4 64)))
            (check-sat)
        )";
        parser.parse_string(smt);
        chk(log.errs.empty(), log.errs.c_str());
        chk(out.str().find("sat\n") != std::string::npos, "wide lazy bv sat model check");
    }

    // 23. Wide BV lazy abstraction: UNSAT via algebraic bounds and Pass 0 congruence + push/pop
    {
        struct CaptureErrLog : LogProxy {
            std::string errs;
            void log(int level, const std::string& msg) override {
                if (level <= 1) errs += msg + "\n";
            }
        } log;
        OptionMap opts(log);
        std::ostringstream out;
        HelixSolver solver(opts);
        SMTLIB2Parser parser(solver, opts, out);
        std::string smt = R"(
            (set-option :print-success false)
            (set-option :produce-models true)
            (set-option :model-check-mode true)
            (set-logic QF_BV)
            (declare-fun x () (_ BitVec 128))
            (declare-fun y () (_ BitVec 128))
            (declare-fun z () (_ BitVec 128))
            (push 1)
            (assert (= x y))
            (assert (distinct (bvmul x z) (bvmul z y)))
            (check-sat)
            (pop 1)
            (push 1)
            (assert (distinct y (_ bv0 128)))
            (assert (bvugt (bvudiv x y) x))
            (check-sat)
            (pop 1)
            (push 1)
            (assert (= x (_ bv2 128)))
            (assert (= (bvmul x y) (_ bv3 128)))
            (check-sat)
            (pop 1)
            (assert (= x (_ bv0 128)))
            (assert (= (bvudiv y x) (bvnot (_ bv0 128))))
            (check-sat)
        )";
        parser.parse_string(smt);
        chk(log.errs.empty(), log.errs.c_str());
        std::string s = out.str();
        chk(s == "unsat\nunsat\nunsat\nsat\n", ("wide lazy bv push/pop got: " + s).c_str());
    }

    // 24. Wide BV lazy abstraction: MIN_INT / -1 and srem/smod edge cases
    {
        struct CaptureErrLog : LogProxy {
            std::string errs;
            void log(int level, const std::string& msg) override {
                if (level <= 1) errs += msg + "\n";
            }
        } log;
        OptionMap opts(log);
        std::ostringstream out;
        HelixSolver solver(opts);
        SMTLIB2Parser parser(solver, opts, out);
        std::string smt = R"(
            (set-option :produce-models true)
            (set-option :model-check-mode true)
            (set-logic QF_BV)
            (declare-fun a () (_ BitVec 64))
            (declare-fun b () (_ BitVec 64))
            (assert (= a (_ bv9223372036854775808 64)))
            (assert (= b (_ bv18446744073709551615 64)))
            (assert (= (bvsdiv a b) a))
            (assert (= (bvsrem a b) (_ bv0 64)))
            (assert (= (bvsmod a b) (_ bv0 64)))
            (check-sat)
        )";
        parser.parse_string(smt);
        chk(log.errs.empty(), log.errs.c_str());
        chk(out.str().find("sat\n") != std::string::npos, "wide lazy bv MIN_INT/-1 sat");
    }

    // 25. Wide lazy bvumulo/bvsmulo, bvsdivo(x, x), bvsrem/bvsmod signed range bounds
    {
        struct CaptureErrLog : LogProxy {
            std::string errs;
            void log(int level, const std::string& msg) override {
                if (level <= 1) errs += msg + "\n";
            }
        } log;
        OptionMap opts(log);
        std::ostringstream out;
        HelixSolver solver(opts);
        SMTLIB2Parser parser(solver, opts, out);
        std::string smt = R"(
            (set-option :print-success false)
            (set-option :produce-models true)
            (set-option :model-check-mode true)
            (set-logic QF_BV)
            (declare-fun x () (_ BitVec 256))
            (declare-fun y () (_ BitVec 64))
            (declare-fun z () (_ BitVec 4))
            (push 1)
            (assert (bvsdivo z z))
            (assert (bvsmulo x x))
            (check-sat)
            (pop 1)
            (push 1)
            (assert (bvsle (bvsmod (_ bv13415129572683545996 64) y)
                           (bvadd #x1e7457b0aed0cfdc (_ bv9223372036854775807 64))))
            (check-sat)
            (pop 1)
            (push 1)
            (assert (bvumulo (_ bv3 128) (_ bv5 128)))
            (check-sat)
            (pop 1)
            (assert (bvsmulo (_ bv18446744073709551615 64) (_ bv9223372036854775808 64)))
            (check-sat)
        )";
        parser.parse_string(smt);
        chk(log.errs.empty(), log.errs.c_str());
        std::string s = out.str();
        chk(s == "unsat\nunsat\nunsat\nsat\n", ("wide lazy ovf/smod got: " + s).c_str());
    }

    // 26. ALL logic without quantifiers keeps fast BvTheory path under :produce-unsat-cores true
    {
        struct CaptureErrLog : LogProxy {
            std::string errs;
            void log(int level, const std::string& msg) override {
                if (level <= 1) errs += msg + "\n";
            }
        } log;
        OptionMap opts(log);
        std::ostringstream out;
        HelixSolver solver(opts);
        SMTLIB2Parser parser(solver, opts, out);
        std::string smt = R"(
            (set-option :print-success false)
            (set-option :produce-unsat-cores true)
            (set-logic ALL)
            (declare-sort U0 0)
            (declare-const u1 U0)
            (declare-const b4 Bool)
            (declare-const x32_5 (_ BitVec 32))
            (declare-const x32_6 (_ BitVec 32))
            (declare-const a7 (Array (_ BitVec 32) (_ BitVec 32)))
            (assert (! (distinct (bvadd x32_6 x32_5) (bvand (bvsdiv x32_6 x32_5) (bvand x32_6 x32_5)) (_ bv1 32)) :named c0))
            (assert (! (bvsle (select a7 (ite b4 x32_5 x32_5)) x32_6) :named c1))
            (assert (! (= (concat (_ bv1 27) (ite b4 #b11110 (_ bv1 5))) x32_5) :named c3))
            (assert (! (ite b4 b4 b4) :named c4))
            (assert (! (= u1 u1) :named c5))
            (check-sat)
        )";
        parser.parse_string(smt);
        chk(log.errs.empty(), log.errs.c_str());
        chk(out.str() == "sat\n", ("ALL + produce-unsat-cores fast BV got: " + out.str()).c_str());
    }

    // 27. Incremental bv_merge_ must not poison bool_cache_ / bv_cache_ across pop()
    {
        struct CaptureErrLog : LogProxy {
            std::string errs;
            void log(int level, const std::string& msg) override {
                if (level <= 1) errs += msg + "\n";
            }
        } log;
        OptionMap opts(log);
        std::ostringstream out;
        HelixSolver solver(opts);
        SMTLIB2Parser parser(solver, opts, out);
        std::string smt = R"(
            (set-option :print-success false)
            (set-logic QF_BV)
            (declare-fun x () (_ BitVec 32))
            (declare-fun y () (_ BitVec 32))
            (declare-fun a () (_ BitVec 8))
            (declare-fun b () (_ BitVec 8))
            (push 1)
            (assert (= x y))
            (check-sat)
            (pop 1)
            (push 1)
            (assert (not (= x y)))
            (check-sat)
            (pop 1)
            (push 1)
            (assert (bvslt ((_ sign_extend 24) a) (_ bv0 32)))
            (check-sat)
            (pop 1)
            (push 1)
            (assert (= ((_ sign_extend 24) a) ((_ sign_extend 24) b)))
            (check-sat)
            (pop 1)
            (push 1)
            (assert (not (= ((_ sign_extend 24) b) ((_ sign_extend 24) a))))
            (check-sat)
            (pop 1)
        )";
        parser.parse_string(smt);
        chk(log.errs.empty(), log.errs.c_str());
        chk(out.str() == "sat\nsat\nsat\nsat\nsat\n",
            ("incremental bv_merge cache isolation got: " + out.str()).c_str());
    }

    std::cout << "[PASS] test_bv_ashr_core_routing_and_const_regressions\n";
}

static void test_bv_intro_pow2() {
    auto chk = [](bool cond, const char* msg) {
        if (!cond) { std::cerr << "FAIL [bv_intro_pow2]: " << msg << "\n"; std::abort(); }
    };
    struct ErrLog : LogProxy {
        std::string errs;
        void log(int level, const std::string& msg) override {
            if (level <= LOGLEVEL_ERROR) errs += msg + "\n";
        }
    };

    // 1. Direct BvPreproc::apply_intro_pow2 checks
    {
        Theory th(Logics::value_of("QF_BV"));
        bv::BvRewriter rw(th);
        Sort* bv8 = th.get_bitvec_sort(8);
        Sort* bv1 = th.get_bitvec_sort(1);
        Sort* s8[2] = {bv8, bv8};
        Sort* s1[2] = {bv1, bv1};
        Term* x = th.term(th.declare_fun("x", {}, bv8));
        Term* b = th.term(th.declare_fun("b", {}, bv1));
        Term* z8 = th.bitvec_const(BigInt(0), 8);
        Term* o8 = th.bitvec_const(BigInt(1), 8);
        Term* m1_8 = th.bitvec_const(BigInt(255), 8);
        Term* z1 = th.bitvec_const(BigInt(0), 1);
        Term* o1 = th.bitvec_const(BigInt(1), 1);

        Term* eq1 = th.mk_eq(th.term(th.get_function(smtlib::BVAND, s8), x,
                                     th.term(th.get_function(smtlib::BVSUB, s8), x, o8)), z8);
        Term* eq2 = th.mk_eq(z8, th.term(th.get_function(smtlib::BVAND, s8),
                                         th.term(th.get_function(smtlib::BVADD, s8), x, m1_8), x));
        Term* neg = th.mk_not(eq1);
        Term* w1 = th.mk_eq(th.term(th.get_function(smtlib::BVAND, s1), b,
                                    th.term(th.get_function(smtlib::BVSUB, s1), b, o1)), z1);

        std::vector<Term*> as1{eq1};
        chk(bv::BvPreproc::apply_intro_pow2(th, rw, as1, {}), "expected eq1 rewritten");
        chk(as1[0]->is_application() && as1[0]->as_app()->function()->name() == smtlib::EQUALS, "eq1 result not =");
        chk(as1[0]->as_app()->param(0) == x, "eq1 lhs should be x");
        chk(as1[0]->as_app()->param(1)->as_app()->function()->name() == smtlib::BVSHL, "eq1 rhs should be bvshl");

        std::vector<Term*> as2{eq2};
        chk(bv::BvPreproc::apply_intro_pow2(th, rw, as2, {}), "expected eq2 rewritten");
        chk(as2[0]->as_app()->param(0) == x &&
            as2[0]->as_app()->param(1)->as_app()->function()->name() == smtlib::BVSHL,
            "eq2 symmetric bvadd -1 form failed");

        std::vector<Term*> as_neg{neg};
        chk(!bv::BvPreproc::apply_intro_pow2(th, rw, as_neg, {}), "negated eq1 must NOT be rewritten");
        chk(as_neg[0] == neg, "negated eq1 changed");

        std::vector<Term*> as_w1{w1};
        chk(!bv::BvPreproc::apply_intro_pow2(th, rw, as_w1, {}), "1-bit BV must NOT be rewritten");
    }

    // 2. Exhaustive 4-bit equivalence check + no @bvpow2 leakage in get-model
    for (int k = 0; k < 16; ++k) {
        ErrLog log;
        OptionMap opts(log, false);
        opts.set(":print-success", false);
        opts.set(":produce-models", true);
        opts.set(":model-check-mode", true);
        std::ostringstream out;
        HelixSolver solver(opts);
        SMTLIB2Parser parser(solver, opts, out);
        std::string smt = "(set-logic QF_BV)(declare-const x (_ BitVec 4))"
                          "(assert (= (bvand x (bvsub x (_ bv1 4))) (_ bv0 4)))"
                          "(assert (= x (_ bv" + std::to_string(k) + " 4)))"
                          "(check-sat)(get-model)";
        parser.parse_string(smt);
        chk(log.errs.empty(), log.errs.c_str());
        bool expect_sat = (k == 0) || ((k & (k - 1)) == 0);
        if (expect_sat) {
            chk(out.str().rfind("sat\n", 0) == 0, "4-bit pow2 expected sat");
            chk(out.str().find("@bvpow2") == std::string::npos, "get-model leaked @bvpow2");
        } else {
            chk(out.str().rfind("unsat\n", 0) == 0, "4-bit pow2 expected unsat");
        }
    }

    // 3. 64-bit UNSAT check via pow2 encoding
    {
        ErrLog log;
        OptionMap opts(log, false);
        opts.set(":print-success", false);
        std::ostringstream out;
        HelixSolver solver(opts);
        SMTLIB2Parser parser(solver, opts, out);
        parser.parse_string(R"(
            (set-logic QF_BV)
            (declare-const x (_ BitVec 64))
            (assert (= (bvand x (bvsub x (_ bv1 64))) (_ bv0 64)))
            (assert (bvugt x (_ bv0 64)))
            (assert (bvult x (_ bv32 64)))
            (assert (distinct x (_ bv1 64) (_ bv2 64) (_ bv4 64) (_ bv8 64) (_ bv16 64)))
            (check-sat)
        )");
        chk(log.errs.empty(), log.errs.c_str());
        chk(out.str() == "unsat\n", ("64-bit pow2 got: " + out.str()).c_str());
    }

    std::cout << "[PASS] test_bv_intro_pow2\n";
}

static void test_bv_phase1_rewrites() {
    auto chk = [](bool cond, const char* msg) {
        if (!cond) { std::cerr << "FAIL [bv_phase1_rewrites]: " << msg << "\n"; std::abort(); }
    };
    DefaultLogger silent;
    silent.set_loglevel(LogProxy::LOGLEVEL_OFF);
#ifdef HELIX_HAS_CADICAL
    constexpr std::string_view kBvBackend = "cadical";
#else
    constexpr std::string_view kBvBackend = "auto";
#endif

    Theory th(Logics::value_of("QF_BV"));
    bv::BvRewriter rw(th);
    Sort* bv32 = th.get_bitvec_sort(32);
    Sort* bv8 = th.get_bitvec_sort(8);
    Sort* bv4 = th.get_bitvec_sort(4);
    Sort* bv1 = th.get_bitvec_sort(1);
    Sort* s32_2[2] = {bv32, bv32};
    Sort* s8_2[2] = {bv8, bv8};
    Sort* s4_2[2] = {bv4, bv4};
    auto mk_zext = [&](uint32_t k, Term* t) -> Term* {
        std::string ks = std::to_string(k);
        std::array<std::string_view, 1> sv{ks};
        std::array<Sort*, 1> s1{t->sort()};
        return th.term(th.get_function_with_result(smtlib::ZERO_EXTEND, sv, nullptr, s1), t);
    };
    auto mk_ext = [&](Term* t, uint32_t hi, uint32_t lo) -> Term* {
        std::string sh = std::to_string(hi), sl = std::to_string(lo);
        std::array<std::string_view, 2> sv{sh, sl};
        std::array<Sort*, 1> s1{t->sort()};
        return th.term(th.get_function_with_result(smtlib::EXTRACT, sv, nullptr, s1), t);
    };
    auto mk_cat = [&](Term* hi, Term* lo) -> Term* {
        Sort* sc[2] = {hi->sort(), lo->sort()};
        return th.term(th.get_function(smtlib::CONCAT, sc), hi, lo);
    };

    Term* b0 = th.term(th.declare_fun("b0", {}, bv8));
    Term* b1 = th.term(th.declare_fun("b1", {}, bv8));
    Term* b2 = th.term(th.declare_fun("b2", {}, bv8));
    Term* b3 = th.term(th.declare_fun("b3", {}, bv8));
    Term* x8 = th.term(th.declare_fun("x8", {}, bv8));
    Term* y8 = th.term(th.declare_fun("y8", {}, bv8));
    Term* z8 = th.term(th.declare_fun("z8", {}, bv8));
    Term* x32 = th.term(th.declare_fun("x32", {}, bv32));
    Term* y32 = th.term(th.declare_fun("y32", {}, bv32));
    Term* z32 = th.term(th.declare_fun("z32", {}, bv32));
    Term* x4 = th.term(th.declare_fun("x4", {}, bv4));
    Term* cbool = th.term(th.declare_fun("cbool", {}, th.bool_sort()));

    // 1. N-ary disjoint-interval BVOR / BVADD -> zero-gate concat (4-byte little-endian load)
    FunctionSymbol* or32 = th.get_function(smtlib::BVOR, s32_2);
    FunctionSymbol* add32 = th.get_function(smtlib::BVADD, s32_2);
    FunctionSymbol* shl32 = th.get_function(smtlib::BVSHL, s32_2);
    Term* s0 = mk_zext(24, b0);
    Term* s1 = th.term(shl32, mk_zext(24, b1), th.bitvec_const(BigInt(8), 32));
    Term* s2 = th.term(shl32, mk_zext(24, b2), th.bitvec_const(BigInt(16), 32));
    Term* s3 = th.term(shl32, mk_zext(24, b3), th.bitvec_const(BigInt(24), 32));
    Term* want_cat = mk_cat(b3, mk_cat(b2, mk_cat(b1, b0)));
    Term* or4 = th.term(or32, th.term(or32, s0, s1), th.term(or32, s2, s3));
    Term* add4 = th.term(add32, th.term(add32, s0, s1), th.term(add32, s2, s3));
    chk(rw.rewrite(or4, {}) == want_cat, "n-ary disjoint BVOR -> concat");
    chk(rw.rewrite(add4, {}) == want_cat, "n-ary disjoint BVADD -> concat");
    // Overlapping slices must NOT merge into concat.
    Term* ov_s1 = th.term(shl32, mk_zext(24, b1), th.bitvec_const(BigInt(4), 32));
    Term* ov_res = rw.rewrite(th.term(or32, s0, ov_s1), {});
    chk(ov_res->is_application() && ov_res->as_app()->function()->name() != smtlib::CONCAT,
        "overlapping BVOR must not merge to concat");

    // 2. Recursive (= (bvand ...) all1) and (= (bvor ...) 0), symmetric const checks, low-bits mask, ite const
    FunctionSymbol* and8 = th.get_function(smtlib::BVAND, s8_2);
    FunctionSymbol* or8 = th.get_function(smtlib::BVOR, s8_2);
    Term* all1_8 = th.bitvec_const(BigInt(255), 8);
    Term* zero_8 = th.bitvec_const(BigInt(0), 8);
    Term* nested_and_eq = th.mk_eq(th.term(and8, th.term(and8, x8, y8), th.term(and8, y8, z8)), all1_8);
    Term* rw_and_eq = rw.rewrite(nested_and_eq, {});
    chk(rw_and_eq->is_application() && rw_and_eq->as_app()->function()->name() == smtlib::AND &&
            rw_and_eq->as_app()->num_params() == 3,
        "recursive (= (bvand ...) all1) flattened and deduped");
    Term* nested_or_eq = th.mk_eq(th.term(or8, th.term(or8, x8, y8), z8), zero_8);
    Term* rw_or_eq = rw.rewrite(nested_or_eq, {});
    chk(rw_or_eq->is_application() && rw_or_eq->as_app()->function()->name() == smtlib::AND &&
            rw_or_eq->as_app()->num_params() == 3,
        "recursive (= (bvor ...) 0) flattened");
    chk(rw.rewrite(th.mk_eq(th.term(and8, th.bitvec_const(BigInt(0x0f), 8), x8), th.bitvec_const(BigInt(0x10), 8)), {})
            == th.false_term(), "symmetric bvand param(0) const contradiction");
    chk(rw.rewrite(th.mk_eq(th.term(or8, th.bitvec_const(BigInt(0x10), 8), x8), zero_8), {})
            == th.false_term(), "symmetric bvor param(0) const contradiction");
    Term* low_mask_eq = rw.rewrite(th.mk_eq(th.term(and8, x8, th.bitvec_const(BigInt(0x07), 8)), zero_8), {});
    chk(low_mask_eq == th.mk_eq(mk_ext(x8, 2, 0), th.bitvec_const(BigInt(0), 3)),
        "low-bits mask narrowing (= (bvand x 7) 0)");
    Term* nonlow_mask_eq = rw.rewrite(th.mk_eq(th.term(and8, x8, th.bitvec_const(BigInt(0x05), 8)), zero_8), {});
    chk(nonlow_mask_eq->as_app()->param(0)->as_app()->function()->name() == smtlib::BVAND,
        "non-low-bits mask must not narrow");
    Term* ite_same = th.mk_eq(th.mk_ite(cbool, th.bitvec_const(BigInt(1), 1), th.bitvec_const(BigInt(1), 1)),
                              th.bitvec_const(BigInt(1), 1));
    chk(rw.rewrite(ite_same, {}) == th.true_term(), "(= (ite c 1 1) 1) -> true");

    // 3. Conservative unsigned interval folding + leading-zero narrowing
    Term* zx8 = mk_zext(24, x8);
    chk(rw.rewrite(th.term(th.get_function(smtlib::BVULT, s32_2), zx8, th.bitvec_const(BigInt(300), 32)), {})
            == th.true_term(), "bvult zero_extend < 300 -> true");
    chk(rw.rewrite(th.term(th.get_function(smtlib::BVUGE, s32_2), zx8, th.bitvec_const(BigInt(300), 32)), {})
            == th.false_term(), "bvuge zero_extend >= 300 -> false");
    chk(rw.rewrite(th.term(th.get_function(smtlib::BVULT, s32_2), zx8, th.bitvec_const(BigInt(10), 32)), {})
            == th.term(th.get_function(smtlib::BVULT, s8_2), x8, th.bitvec_const(BigInt(10), 8)),
        "bvult zero_extend < 10 narrowed to 8-bit");
    Term* lshr_zx = th.term(th.get_function(smtlib::BVLSHR, s32_2), zx8, th.bitvec_const(BigInt(8), 32));
    chk(rw.rewrite(th.term(th.get_function(smtlib::BVULT, s32_2), lshr_zx, th.bitvec_const(BigInt(1), 32)), {})
            == th.true_term(), "bvult (lshr (zext x8) 8) 1 -> true");

    // 4. Exhaustive 4-bit soundness check for wrap-around self-add comparisons
    {
        bv::BvTheory chk_t(th, silent);
        FunctionSymbol* add4f = th.get_function(smtlib::BVADD, s4_2);
        const char* cmps[] = {smtlib::BVULT, smtlib::BVULE, smtlib::BVUGT, smtlib::BVUGE};
        for (uint32_t c : {1u, 3u, 8u, 15u}) {
            Term* ct = th.bitvec_const(BigInt(c), 4);
            Term* xp = th.term(add4f, x4, ct);
            for (const char* cmp : cmps) {
                FunctionSymbol* cf = th.get_function(cmp, s4_2);
                for (int swap = 0; swap < 2; ++swap) {
                    Term* orig = swap ? th.term(cf, xp, x4) : th.term(cf, x4, xp);
                    Term* simp = rw.rewrite(orig, {});
                    chk_t.reset();
                    chk(chk_t.solve(std::vector<Term*>{th.mk_distinct(std::array<Term*, 2>{orig, simp})},
                                    {}, kBvBackend) == bv::BvResult::UNSAT,
                        "wrap-around self-add cmp soundness");
                }
            }
        }
    }

    // 5. BVSUB expansion inside BVADD (QF_ABV/scrambled362704 pattern)
    FunctionSymbol* sub32 = th.get_function(smtlib::BVSUB, s32_2);
    Term* four32 = th.bitvec_const(BigInt(4), 32);
    chk(rw.rewrite(th.term(add32, four32, th.term(sub32, x32, four32)), {}) == x32,
        "(bvadd 4 (bvsub x 4)) -> x");
    chk(rw.rewrite(th.term(add32, y32, th.term(sub32, x32, y32)), {}) == x32,
        "(bvadd y (bvsub x y)) -> x");
    Term* unsimp = rw.rewrite(th.term(add32, y32, th.term(sub32, x32, z32)), {});
    chk(unsimp->is_application() && unsimp->as_app()->function()->name() == smtlib::BVADD &&
            (unsimp->as_app()->param(0)->as_app()->function()->name() == smtlib::BVSUB ||
             unsimp->as_app()->param(1)->as_app()->function()->name() == smtlib::BVSUB),
        "non-cancelling (bvadd y (bvsub x z)) keeps BVSUB DAG node");

    // 6. Top-level AND re-flattening triggers chained substitution inside BvTheory
    {
        bv::BvTheory bvt(th, silent);
        Term* eq_and = th.mk_eq(th.term(and8, x8, y8), all1_8);
        Term* bad = th.mk_distinct(std::array<Term*, 2>{x8, y8});
        chk(bvt.solve(std::vector<Term*>{eq_and, bad}, {}, kBvBackend) == bv::BvResult::UNSAT,
            "reflatten (= (bvand x y) all1) -> subst -> UNSAT");
        (void)bv1;
    }

    std::cout << "[PASS] test_bv_phase1_rewrites\n";
}

static void test_bv_phase2_normalize_and_subst() {
    auto chk = [](bool cond, const char* msg) {
        if (!cond) { std::cerr << "FAIL [bv_phase2]: " << msg << "\n"; std::abort(); }
    };
    DefaultLogger silent;
    silent.set_loglevel(LogProxy::LOGLEVEL_OFF);
#ifdef HELIX_HAS_CADICAL
    constexpr std::string_view kBvBackend = "cadical";
#else
    constexpr std::string_view kBvBackend = "auto";
#endif

    Theory th(Logics::value_of("QF_BV"));
    bv::BvRewriter rw(th);
    Sort* bv8 = th.get_bitvec_sort(8);
    Sort* bv4 = th.get_bitvec_sort(4);
    Sort* bv32 = th.get_bitvec_sort(32);
    Sort* s8_2[2] = {bv8, bv8};
    Sort* s8_1[1] = {bv8};
    Sort* s4_2[2] = {bv4, bv4};
    Sort* s32_2[2] = {bv32, bv32};
    Sort* s32_1[1] = {bv32};
    FunctionSymbol* add8 = th.get_function(smtlib::BVADD, s8_2);
    FunctionSymbol* neg8 = th.get_function(smtlib::BVNEG, s8_1);
    FunctionSymbol* mul8 = th.get_function(smtlib::BVMUL, s8_2);
    FunctionSymbol* add4 = th.get_function(smtlib::BVADD, s4_2);
    FunctionSymbol* mul4 = th.get_function(smtlib::BVMUL, s4_2);
    FunctionSymbol* add32 = th.get_function(smtlib::BVADD, s32_2);
    FunctionSymbol* neg32 = th.get_function(smtlib::BVNEG, s32_1);

    Term* x = th.term(th.declare_fun("p2_x", {}, bv8));
    Term* y = th.term(th.declare_fun("p2_y", {}, bv8));
    Term* z = th.term(th.declare_fun("p2_z", {}, bv8));
    Term* a4 = th.term(th.declare_fun("p2_a4", {}, bv4));
    Term* b4 = th.term(th.declare_fun("p2_b4", {}, bv4));
    Term* c4 = th.term(th.declare_fun("p2_c4", {}, bv4));
    auto mk_cat = [&](Term* hi, Term* lo) -> Term* {
        Sort* sc[2] = {hi->sort(), lo->sort()};
        return th.term(th.get_function(smtlib::CONCAT, sc), hi, lo);
    };
    auto mk_ext = [&](Term* t, uint32_t hi, uint32_t lo) -> Term* {
        std::string sh = std::to_string(hi), sl = std::to_string(lo);
        std::array<std::string_view, 2> sv{sh, sl};
        std::array<Sort*, 1> s1{t->sort()};
        return th.term(th.get_function_with_result(smtlib::EXTRACT, sv, nullptr, s1), t);
    };

    // 1. DAG-preserving BVADD constant hoisting & deep topological cancellation
    Term* s_dag = th.term(add32, th.term(th.declare_fun("p2_v0", {}, bv32)),
                          th.term(th.declare_fun("p2_v1", {}, bv32)));
    for (int i = 2; i < 40; ++i) {
        Term* vi = th.term(th.declare_fun("p2_v" + std::to_string(i), {}, bv32));
        s_dag = th.term(add32, s_dag, vi);
    }
    Term* s_minus_726 = rw.rewrite(th.term(add32, s_dag, th.bitvec_const(BigInt((uint64_t{1} << 32) - 726), 32)), {});
    Term* neg_s_m = rw.rewrite(th.term(neg32, s_minus_726), {});
    Term* cancelled = rw.rewrite(th.term(add32, s_dag, neg_s_m), {});
    chk(cancelled == th.bitvec_const(BigInt(726), 32), "deep topological BVADD cancellation -> 726");

    Term* w8 = th.term(th.declare_fun("p2_w", {}, bv8));
    Term* p_s = th.term(add8, x, y);
    Term* p_t = th.term(add8, z, w8);
    Term* hoisted = rw.rewrite(th.term(add8,
                                       th.term(add8, th.bitvec_const(BigInt(1), 8), p_s),
                                       th.term(add8, th.bitvec_const(BigInt(2), 8), p_t)), {});
    chk(hoisted->is_application() && hoisted->as_app()->function()->name() == smtlib::BVADD &&
            hoisted->as_app()->param(0) == th.bitvec_const(BigInt(3), 8),
        "binary BVADD hoists combined constant to param(0)");
    Term* inner = hoisted->as_app()->param(1);
    chk(inner->is_application() && inner->as_app()->function()->name() == smtlib::BVADD &&
            ((inner->as_app()->param(0) == p_s && inner->as_app()->param(1) == p_t) ||
             (inner->as_app()->param(0) == p_t && inner->as_app()->param(1) == p_s)),
        "binary BVADD constant hoisting preserves shared subterms");

    // 2. BvNormalize::normalize_bv_eq and factor_bv_add (AigScore-gated)
    Term* eq_neg = th.mk_eq(th.term(add8, th.term(add8, x, th.term(neg8, y)), th.bitvec_const(BigInt(254), 8)),
                            th.bitvec_const(BigInt(0), 8));
    Term* neq = bv::BvNormalize::normalize_bv_eq(th, eq_neg);
    {
        bv::BvTheory chk_t(th, silent);
        chk(chk_t.solve(std::vector<Term*>{th.mk_distinct(std::array<Term*, 2>{eq_neg, neq})},
                        {}, kBvBackend) == bv::BvResult::UNSAT,
            "normalize_bv_eq soundness");
        chk(neq->is_application() && neq->as_app()->function()->name() == smtlib::EQUALS &&
                neq->to_string().find("bvneg") == std::string::npos,
            "normalize_bv_eq moves negative terms across =");
    }
    Term* sum_mul = th.term(add4, th.term(mul4, a4, b4), th.term(mul4, a4, c4));
    Term* fac = bv::BvNormalize::factor_bv_add(th, sum_mul);
    chk(fac->is_application() && fac->as_app()->function()->name() == smtlib::BVMUL,
        "factor_bv_add factors a*b + a*c -> a*(b+c)");
    {
        bv::BvTheory chk_t(th, silent);
        chk(chk_t.solve(std::vector<Term*>{th.mk_distinct(std::array<Term*, 2>{sum_mul, fac})},
                        {}, kBvBackend) == bv::BvResult::UNSAT,
            "factor_bv_add soundness");
    }

    // 3. BVMUL pow2 -> concat & recursive (= (concat (concat a b) c) const)
    chk(rw.rewrite(th.term(mul8, x, th.bitvec_const(BigInt(4), 8)), {}) ==
            mk_cat(mk_ext(x, 5, 0), th.bitvec_const(BigInt(0), 2)),
        "BVMUL pow2 -> concat(extract, 0)");
    Term* cat3_eq = rw.rewrite(th.mk_eq(mk_cat(mk_cat(x, y), z), th.bitvec_const(BigInt(0x123456), 24)), {});
    chk(cat3_eq->is_application() && cat3_eq->as_app()->function()->name() == smtlib::AND &&
            cat3_eq->as_app()->num_params() == 3,
        "recursive (= (concat (concat x y) z) const) flattens to 3 equalities");
    // Width-shadow regression: (= (concat 0[3] (concat (bvnot b1) (bvnot b1))) 0[5]) must keep width 1!
    {
        Sort* bv1 = th.get_bitvec_sort(1);
        Sort* s1_1[1] = {bv1};
        Term* b1 = th.term(th.declare_fun("p2_b1", {}, bv1));
        Term* nb1 = th.term(th.get_function(smtlib::BVNOT, s1_1), b1);
        Term* w_eq = rw.rewrite(th.mk_eq(mk_cat(th.bitvec_const(BigInt(0), 3), mk_cat(nb1, nb1)),
                                         th.bitvec_const(BigInt(0), 5)), {});
        chk(w_eq == th.mk_eq(b1, th.bitvec_const(BigInt(1), 1)),
            "recursive CONCAT simplify_eq_const must use inner sort width");
    }
    // Negated power-of-2 BVMUL: (* x -4) -> (bvneg (concat (extract 5 0 x) #b00))
    chk(rw.rewrite(th.term(mul8, x, th.bitvec_const(BigInt(252), 8)), {}) ==
            th.term(neg8, mk_cat(mk_ext(x, 5, 0), th.bitvec_const(BigInt(0), 2))),
        "BVMUL neg-pow2 -> bvneg(concat(extract, 0))");

    // 4. Linear BV equality substitution (odd coeff via modinv, even coeff rejected, self-ref rejected)
    {
        Term* lv = nullptr; Term* lr = nullptr;
        Term* eq_odd = th.mk_eq(th.term(add8, th.term(mul8, th.bitvec_const(BigInt(3), 8), x), y),
                                th.bitvec_const(BigInt(7), 8));
        chk(rw.extract_linear_bv_substitution(eq_odd, {}, lv, lr), "extract linear odd coeff");
        chk(lv == x || lv == y, "linear subst var is x or y");
        Term* eq_even = th.mk_eq(th.term(add8, th.term(mul8, th.bitvec_const(BigInt(2), 8), x),
                                         th.term(mul8, th.bitvec_const(BigInt(4), 8), y)),
                                 th.bitvec_const(BigInt(6), 8));
        chk(!rw.extract_linear_bv_substitution(eq_even, {}, lv, lr), "even coeffs not linear-substitutable");
        Term* eq_both = th.mk_eq(th.term(add8, x, y), th.term(add8, x, z));
        Term* lv2 = nullptr; Term* lr2 = nullptr;
        if (rw.extract_linear_bv_substitution(eq_both, {}, lv2, lr2)) {
            chk(lv2 != x, "linear subst rejects var appearing on both sides");
        }
        // End-to-end model check with linear BV substitution & inequality tightening (no @bvtight leak)
        struct CaptureErrLog : LogProxy {
            std::string errs;
            void log(int level, const std::string& msg) override {
                if (level <= LOGLEVEL_ERROR) errs += msg + "\n";
            }
        } log;
        OptionMap opts(log, false);
        opts.set(":print-success", false);
        opts.set(":produce-models", true);
        opts.set(":model-check-mode", true);
        std::ostringstream out;
        HelixSolver solver(opts);
        SMTLIB2Parser parser(solver, opts, out);
        parser.parse_string(R"(
            (set-logic QF_BV)
            (declare-const a (_ BitVec 8))
            (declare-const b (_ BitVec 8))
            (declare-const c (_ BitVec 8))
            (assert (= (bvadd (bvmul (_ bv3 8) a) b) (_ bv10 8)))
            (assert (bvult a (_ bv16 8)))
            (assert (bvuge b (_ bv240 8)))
            (assert (not (bvult c (_ bv224 8))))
            (assert (= (bvadd a b) c))
            (check-sat)
            (get-model)
        )");
        chk(log.errs.empty(), log.errs.c_str());
        chk(out.str().rfind("sat\n", 0) == 0, "linear subst + ineq tighten model check sat");
        chk(out.str().find("@bvtight") == std::string::npos, "get-model must not leak @bvtight");
    }

    // 5. extract_bv_ineq_tightening unit coverage (unsigned, signed, negated)
    {
        Term *tv = nullptr, *tr = nullptr;
        chk(rw.extract_bv_ineq_tightening(
                th.term(th.get_function(smtlib::BVULT, s8_2), x, th.bitvec_const(BigInt(15), 8)),
                {}, tv, tr) && tv == x, "tighten bvult 15");
        chk(rw.extract_bv_ineq_tightening(
                th.mk_not(th.term(th.get_function(smtlib::BVULT, s8_2), x, th.bitvec_const(BigInt(240), 8))),
                {}, tv, tr) && tv == x, "tighten not(bvult 240)");
        chk(rw.extract_bv_ineq_tightening(
                th.term(th.get_function(smtlib::BVSLT, s8_2), x, th.bitvec_const(BigInt(0x8f), 8)),
                {}, tv, tr) && tv == x, "tighten bvslt negative");
        chk(rw.extract_bv_ineq_tightening(
                th.term(th.get_function(smtlib::BVSGE, s8_2), x, th.bitvec_const(BigInt(0x70), 8)),
                {}, tv, tr) && tv == x, "tighten bvsge positive");
    }

    // 6. Exhaustive 3-bit BitBlaster ITE full-adder & bv_ult verification + flattened assert_aig
    {
        bv::BvTheory bvt(th, silent);
        Sort* bv3 = th.get_bitvec_sort(3);
        Sort* s3_2[2] = {bv3, bv3};
        Term* u = th.term(th.declare_fun("p2_bit_u3", {}, bv3));
        Term* v = th.term(th.declare_fun("p2_bit_v3", {}, bv3));
        for (uint32_t i = 0; i < 8; ++i) {
            Term* ic = th.bitvec_const(BigInt(i), 3);
            for (uint32_t j = 0; j < 8; ++j) {
                Term* jc = th.bitvec_const(BigInt(j), 3);
                std::array<Term*, 4> eqs{
                    th.mk_eq(th.term(th.get_function(smtlib::BVADD, s3_2), u, v),
                             th.bitvec_const(BigInt((i + j) & 7), 3)),
                    th.mk_eq(th.term(th.get_function(smtlib::BVSUB, s3_2), u, v),
                             th.bitvec_const(BigInt((i - j) & 7), 3)),
                    th.mk_eq(th.term(th.get_function(smtlib::BVMUL, s3_2), u, v),
                             th.bitvec_const(BigInt((i * j) & 7), 3)),
                    th.mk_eq(th.term(th.get_function(smtlib::BVULT, s3_2), u, v),
                             (i < j) ? th.true_term() : th.false_term())};
                std::vector<Term*> as{th.mk_eq(u, ic), th.mk_eq(v, jc), th.mk_not(th.mk_and(eqs))};
                bvt.reset();
                chk(bvt.solve(as, {}, kBvBackend) == bv::BvResult::UNSAT,
                    "exhaustive 3-bit compact adder/mul/ult + flattened assert_aig");
            }
        }
    }

    std::cout << "[PASS] test_bv_phase2_normalize_and_subst\n";
}

static void test_bv_phase3_abstraction_lemmas() {
    auto chk = [](bool cond, const char* msg) {
        if (!cond) { std::cerr << "FAIL [bv_phase3]: " << msg << "\n"; std::abort(); }
    };
    // 1. Exhaustive soundness check of ALL MUL/UDIV/UREM word-level lemmas for w = 3, 4, 5
    //    On every valid triple (va, vb, exact_op(va, vb)), ZERO lemmas may trigger as violated!
    for (uint32_t w : {3u, 4u, 5u}) {
        bv::AigMgr aig;
        bv::BitBlaster bb(aig);
        uint64_t dom = uint64_t(1) << w;
        uint64_t mask_w = dom - 1;
        auto noop_emit = [&](const std::vector<bv::AigLit>&) {
            chk(false, "sound word-level lemma falsely triggered on exact triple!");
            return true;
        };
        for (uint64_t a = 0; a < dom; ++a) {
            bv::Bits ab = bb.bv_const(BigInt(a), w);
            // Exhaustive bv_mul_square check
            bv::Bits sq = bb.bv_mul_square(ab);
            uint64_t sq_val = 0;
            for (uint32_t bi = 0; bi < w; ++bi) {
                chk(bv::aig_is_const(sq[bi]), "bv_mul_square const fold");
                if (sq[bi] == bv::AIG_TRUE) sq_val |= (uint64_t(1) << bi);
            }
            chk(sq_val == ((a * a) & mask_w), "bv_mul_square exact value");

            for (uint64_t b = 0; b < dom; ++b) {
                bv::Bits bb_bits = bb.bv_const(BigInt(b), w);
                uint64_t mul_t = (a * b) & mask_w;
                uint64_t udiv_t = (b == 0) ? mask_w : (a / b);
                uint64_t urem_t = (b == 0) ? a : (a % b);
                uint64_t lm = 0;
                chk(!bv::emit_violated_mul_lemmas(aig, bb, w, ab, bb_bits, bb.bv_const(BigInt(mul_t), w),
                                                   BigInt(a), BigInt(b), BigInt(mul_t), lm, noop_emit),
                    "MUL lemma sound");
                lm = 0;
                chk(!bv::emit_violated_udiv_lemmas(aig, bb, w, ab, bb_bits, bb.bv_const(BigInt(udiv_t), w),
                                                    BigInt(a), BigInt(b), BigInt(udiv_t), lm, noop_emit),
                    "UDIV lemma sound");
                lm = 0;
                chk(!bv::emit_violated_urem_lemmas(aig, bb, w, ab, bb_bits, bb.bv_const(BigInt(urem_t), w),
                                                    BigInt(a), BigInt(b), BigInt(urem_t), lm, noop_emit),
                    "UREM lemma sound");
            }
        }
    }

    // 2. Verify bv_mul_square symbolically via CaDiCaL for w = 1..6
#ifdef HELIX_HAS_CADICAL
    {
        Theory th(Logics::value_of("QF_BV"));
        DefaultLogger silent;
        silent.set_loglevel(LogProxy::LOGLEVEL_OFF);
        for (uint32_t w : {1u, 2u, 3u, 4u, 5u, 6u}) {
            bv::AigMgr aig;
            bv::BitBlaster bb(aig);
            auto sat = make_sat_solver("cadical", th, silent);
            bv::AigCnfEncoder enc(aig, *sat);
            bv::Bits x = bb.bv_var(w);
            enc.assert_aig(aig.mk_not(bb.bv_eq(bb.bv_mul_square(x), bb.bv_mul(x, x))), 0);
            chk(sat->solve() == SatSolver::UNSAT, "symbolic bv_mul_square == bv_mul(x, x)");
        }
    }
#endif

    // 3. Verify wide lazy op lemma actually fires on a violated triple (w = 64)
    {
        bv::AigMgr aig;
        bv::BitBlaster bb(aig);
        bv::Bits x = bb.bv_var(64), s = bb.bv_var(64), t = bb.bv_var(64);
        uint64_t lm = 0;
        size_t fired = 0;
        bool ok = bv::emit_violated_mul_lemmas(
            aig, bb, 64, x, s, t, BigInt(2), BigInt(4), BigInt(3), lm,
            [&](const std::vector<bv::AigLit>&) { ++fired; return true; });
        chk(ok && fired == 1 && lm != 0, "wide MUL emits one violated lemma per round");
        // Subsequent calls advance through remaining violated lemmas without repeating bits.
        uint64_t prev_lm = lm;
        size_t rounds = 1;
        while (rounds < 64) {
            fired = 0;
            bool more = bv::emit_violated_mul_lemmas(
                aig, bb, 64, x, s, t, BigInt(2), BigInt(4), BigInt(3), lm,
                [&](const std::vector<bv::AigLit>&) { ++fired; return true; });
            if (!more) {
                chk(fired == 0, "no emission when exhausted");
                break;
            }
            chk(fired == 1 && (lm & ~prev_lm) != 0, "each round emits a fresh single lemma");
            prev_lm = lm;
            ++rounds;
        }
        chk(rounds < 64, "emitted_mask terminates and deduplicates word lemmas");
    }

    // 4. End-to-end wide 128-bit squaring & division check
    {
        struct CaptureErrLog : LogProxy {
            std::string errs;
            void log(int level, const std::string& msg) override {
                if (level <= LOGLEVEL_ERROR) errs += msg + "\n";
            }
        } log;
        OptionMap opts(log, false);
        opts.set(":print-success", false);
        opts.set(":produce-models", true);
        opts.set(":model-check-mode", true);
        std::ostringstream out;
        HelixSolver solver(opts);
        SMTLIB2Parser parser(solver, opts, out);
        parser.parse_string(R"(
            (set-logic QF_BV)
            (declare-const x (_ BitVec 128))
            (declare-const y (_ BitVec 128))
            (push 1)
            (assert (= (bvand (bvmul x x) (_ bv1 128)) (_ bv1 128)))
            (assert (= (bvand x (_ bv1 128)) (_ bv0 128)))
            (check-sat)
            (pop 1)
            (push 1)
            (assert (= y (bvudiv x (_ bv3 128))))
            (assert (bvugt y x))
            (check-sat)
            (pop 1)
            (assert (= x (_ bv11 128)))
            (assert (= y (bvmul x x)))
            (check-sat)
            (get-model)
        )");
        chk(log.errs.empty(), log.errs.c_str());
        chk(out.str().rfind("unsat\nunsat\nsat\n", 0) == 0, "wide 128-bit sq/udiv end-to-end");
    }

    std::cout << "[PASS] test_bv_phase3_abstraction_lemmas\n";
}

static void test_bv_phase4_qe_and_arrays() {
    auto chk = [](bool cond, const char* msg) {
        if (!cond) { std::cerr << "FAIL [bv_phase4]: " << msg << "\n"; std::abort(); }
    };
    struct CaptureErrLog : LogProxy {
        std::string errs;
        void log(int level, const std::string& msg) override {
            if (level <= LOGLEVEL_ERROR) errs += msg + "\n";
        }
    };

    // 1. Array rewrite rules: (store A i (select A i)) -> A and (= (store A i v) A) <=> (= (select A i) v)
    {
        Theory th(Logics::value_of("QF_ABV"));
        bv::BvRewriter rw(th);
        Sort* bv8 = th.get_bitvec_sort(8);
        Sort* arr_s = th.get_array_sort(bv8, bv8);
        Term* A = th.term(th.declare_fun("p4_A", {}, arr_s));
        Term* i = th.term(th.declare_fun("p4_i", {}, bv8));
        Term* v = th.term(th.declare_fun("p4_v", {}, bv8));
        FunctionSymbol* sel_f = th.get_select_fun(arr_s);
        FunctionSymbol* st_f = th.get_store_fun(arr_s);
        Term* sel_ai = th.term(sel_f, A, i);
        Term* st_noop = th.term(st_f, std::array<Term*, 3>{A, i, sel_ai});
        chk(rw.rewrite(st_noop, {}) == A, "(store A i (select A i)) -> A");
        Term* st_v = th.term(st_f, std::array<Term*, 3>{A, i, v});
        chk(rw.rewrite(th.mk_eq(st_v, A), {}) == rw.rewrite(th.mk_eq(sel_ai, v), {}),
            "(= (store A i v) A) -> (= (select A i) v)");
        chk(rw.rewrite(th.mk_eq(A, st_v), {}) == rw.rewrite(th.mk_eq(sel_ai, v), {}),
            "(= A (store A i v)) -> (= (select A i) v)");
    }

    // 2. Existential store-chain elimination (including aliasing indices!)
    {
        CaptureErrLog log;
        OptionMap opts(log, false);
        opts.set(":print-success", false);
        std::ostringstream out;
        HelixSolver solver(opts);
        SMTLIB2Parser parser(solver, opts, out);
        parser.parse_string(R"(
            (set-logic ABV)
            (declare-const A (Array (_ BitVec 8) (_ BitVec 8)))
            (declare-const B (Array (_ BitVec 8) (_ BitVec 8)))
            (declare-const i (_ BitVec 8))
            (declare-const j (_ BitVec 8))
            (push 1)
            (assert (= i j))
            (assert (not (exists ((u (_ BitVec 8)) (v (_ BitVec 8))) (= (store (store A i u) j v) B))))
            (assert (= B (store A i (_ bv42 8))))
            (check-sat)
            (pop 1)
            (push 1)
            (assert (distinct i j))
            (assert (exists ((u (_ BitVec 8)) (v (_ BitVec 8))) (= (store (store A i u) j v) B)))
            (assert (distinct (select A (_ bv0 8)) (select B (_ bv0 8))))
            (assert (distinct i (_ bv0 8)))
            (assert (distinct j (_ bv0 8)))
            (check-sat)
            (pop 1)
        )");
        chk(log.errs.empty(), log.errs.c_str());
        chk(out.str() == "unsat\nunsat\n", ("store-chain QE got: " + out.str()).c_str());
    }

    // 3. Existential shifted-slice equality elimination & extract over bvneg/n-ary bvadd
    {
        CaptureErrLog log;
        OptionMap opts(log, false);
        opts.set(":print-success", false);
        std::ostringstream out;
        HelixSolver solver(opts);
        SMTLIB2Parser parser(solver, opts, out);
        parser.parse_string(R"(
            (set-logic BV)
            (declare-const x (_ BitVec 16))
            (push 1)
            (assert (exists ((a (_ BitVec 16)) (b (_ BitVec 16)))
                      (= (bvadd x (bvmul a (_ bv65520 16))) (bvmul b (_ bv16 16)))))
            (assert (distinct ((_ extract 3 0) x) (_ bv0 4)))
            (check-sat)
            (pop 1)
            (push 1)
            (assert (not (exists ((a (_ BitVec 16)) (b (_ BitVec 16)))
                           (= (bvadd x (bvmul a (_ bv65520 16))) (bvmul b (_ bv16 16))))))
            (assert (= ((_ extract 3 0) x) (_ bv0 4)))
            (check-sat)
            (pop 1)
            (push 1)
            (assert (exists ((a (_ BitVec 16)) (b (_ BitVec 16)))
                      (= (bvadd x (bvmul a (_ bv65520 16))) (bvmul b (_ bv16 16)))))
            (assert (= ((_ extract 3 0) x) (_ bv0 4)))
            (check-sat)
            (pop 1)
        )");
        chk(log.errs.empty(), log.errs.c_str());
        chk(out.str() == "unsat\nunsat\nsat\n", ("shifted-slice QE got: " + out.str()).c_str());
    }

    // 4. Compound equality-to-constant substitution inside quantifier AND-conjuncts & OR-disjuncts
    {
        CaptureErrLog log;
        OptionMap opts(log, false);
        opts.set(":print-success", false);
        std::ostringstream out;
        HelixSolver solver(opts);
        SMTLIB2Parser parser(solver, opts, out);
        parser.parse_string(R"(
            (set-logic BV)
            (declare-const x (_ BitVec 32))
            (declare-const y (_ BitVec 32))
            (assert (not (exists ((z (_ BitVec 32)))
                           (let ((p (bvadd (bvmul x y) (bvmul y y))))
                             (=> (and (= (_ bv0 32) p) (bvult z x)) (bvsge p (_ bv0 32)))))))
            (check-sat)
        )");
        chk(log.errs.empty(), log.errs.c_str());
        chk(out.str() == "unsat\n", ("compound eq const QE got: " + out.str()).c_str());
    }

    std::cout << "[PASS] test_bv_phase4_qe_and_arrays\n";
}

static void test_bv_linear_array_solver() {
    auto chk = [](bool cond, const char* msg) {
        if (!cond) { std::cerr << "FAIL: " << msg << "\n"; std::exit(1); }
    };
    struct CaptureErrLog : LogProxy {
        std::string errs;
        void log(int level, const std::string& msg) override {
            if (level <= 1) errs += msg + "\n";
        }
    };
    // 1. Bare array disequality with zero select/store/const/ite terms
    {
        CaptureErrLog log;
        OptionMap opts(log, false);
        opts.set(":print-success", false);
        std::ostringstream out;
        HelixSolver solver(opts);
        SMTLIB2Parser parser(solver, opts, out);
        parser.parse_string(R"(
            (set-option :produce-models true)
            (set-option :model-check-mode true)
            (set-logic ALL)
            (declare-sort U0 0)
            (declare-const a (Array (_ BitVec 16) U0))
            (declare-const b (Array (_ BitVec 16) U0))
            (assert (distinct a b))
            (check-sat)
        )");
        chk(log.errs.empty(), log.errs.c_str());
        chk(out.str() == "sat\n", "bare distinct arrays sat with valid model");
    }
    // 2. Propagated select-over-store model read recorded for base array model
    {
        CaptureErrLog log;
        OptionMap opts(log, false);
        opts.set(":print-success", false);
        std::ostringstream out;
        HelixSolver solver(opts);
        SMTLIB2Parser parser(solver, opts, out);
        parser.parse_string(R"(
            (set-option :produce-models true)
            (set-option :model-check-mode true)
            (set-logic QF_ABV)
            (declare-const b Bool)
            (declare-const i (_ BitVec 12))
            (declare-const j (_ BitVec 12))
            (declare-const a (Array (_ BitVec 12) Bool))
            (assert (select a i))
            (assert (select (store a i b) j))
            (assert (not b))
            (check-sat)
        )");
        chk(log.errs.empty(), log.errs.c_str());
        chk(out.str() == "sat\n", "propagated select-over-store model read sat");
    }
    // 3. Array-sort ITE merged with active branch in model union-find and const-chain checks
    {
        CaptureErrLog log;
        OptionMap opts(log, false);
        opts.set(":print-success", false);
        std::ostringstream out;
        HelixSolver solver(opts);
        SMTLIB2Parser parser(solver, opts, out);
        parser.parse_string(R"(
            (set-option :produce-models true)
            (set-option :model-check-mode true)
            (set-logic QF_ABV)
            (declare-const b2 Bool)
            (declare-const b3 Bool)
            (declare-const x (_ BitVec 4))
            (declare-const a6 (Array (_ BitVec 4) (Array (_ BitVec 4) (_ BitVec 4))))
            (declare-const a7 (Array (_ BitVec 4) (Array (_ BitVec 4) (_ BitVec 4))))
            (assert b3)
            (assert (= (ite (not b3) a7 a6)
                       (ite b2 ((as const (Array (_ BitVec 4) (Array (_ BitVec 4) (_ BitVec 4))))
                                ((as const (Array (_ BitVec 4) (_ BitVec 4))) x))
                               (store a7 #xf ((as const (Array (_ BitVec 4) (_ BitVec 4))) x)))))
            (check-sat)
            (push 1)
            (assert b2)
            (assert (= a6 ((as const (Array (_ BitVec 4) (Array (_ BitVec 4) (_ BitVec 4))))
                           ((as const (Array (_ BitVec 4) (_ BitVec 4))) (bvadd x #x1)))))
            (check-sat)
            (pop 1)
        )");
        chk(log.errs.empty(), log.errs.c_str());
        chk(out.str() == "sat\nunsat\n", ("array ITE const equality got: " + out.str()).c_str());
    }
    // 4. Direct const-array equality through active array ITE with zero selects
    {
        CaptureErrLog log;
        OptionMap opts(log, false);
        opts.set(":print-success", false);
        std::ostringstream out;
        HelixSolver solver(opts);
        SMTLIB2Parser parser(solver, opts, out);
        parser.parse_string(R"(
            (set-logic QF_ABV)
            (declare-const c Bool)
            (declare-const a (Array (_ BitVec 8) (_ BitVec 8)))
            (assert c)
            (assert (= (ite c ((as const (Array (_ BitVec 8) (_ BitVec 8))) #x00) a)
                       ((as const (Array (_ BitVec 8) (_ BitVec 8))) #x01)))
            (check-sat)
        )");
        chk(log.errs.empty(), log.errs.c_str());
        chk(out.str() == "unsat\n", "const-array eq through active ITE unsat");
    }
    // 5. Outer array indexed by nested arrays detects select-vs-store model collision
    {
        CaptureErrLog log;
        OptionMap opts(log, false);
        opts.set(":print-success", false);
        std::ostringstream out;
        HelixSolver solver(opts);
        SMTLIB2Parser parser(solver, opts, out);
        parser.parse_string(R"(
            (set-option :produce-models true)
            (set-option :model-check-mode true)
            (set-logic QF_ABV)
            (declare-const b1 Bool)
            (declare-const x1 (_ BitVec 1))
            (declare-const x8 (_ BitVec 8))
            (declare-const a6 (Array (_ BitVec 8) (Array (_ BitVec 1) (_ BitVec 1))))
            (declare-const a8 (Array (_ BitVec 8) (Array (_ BitVec 1) (_ BitVec 1))))
            (declare-const a9 (Array (Array (_ BitVec 8) (Array (_ BitVec 1) (_ BitVec 1))) Bool))
            (assert (select (store (store a9 a8 b1) a6 b1)
                            (store (store a8 x8 ((as const (Array (_ BitVec 1) (_ BitVec 1))) x1))
                                   x8 ((as const (Array (_ BitVec 1) (_ BitVec 1))) #b1))))
            (check-sat)
        )");
        chk(log.errs.empty(), log.errs.c_str());
        chk(out.str() == "sat\n", "array-indexed select-vs-store model collision sat");
    }

    std::cout << "[PASS] test_bv_linear_array_solver\n";
}

static void test_bv_step2_preproc_and_gauss() {
    auto run_smt = [](const char* smt, std::string& errs) -> std::string {
        struct CaptureErrLog : LogProxy {
            std::string& e;
            explicit CaptureErrLog(std::string& err_ref) : e(err_ref) {}
            void log(int level, const std::string& msg) override {
                if (level <= 1) e += msg + "\n";
            }
        } log(errs);
        OptionMap opts(log, false);
        opts.set(":print-success", false);
        std::ostringstream out;
        HelixSolver solver(opts);
        SMTLIB2Parser parser(solver, opts, out);
        parser.parse_string(smt);
        return out.str();
    };
    auto chk = [](bool ok, const char* msg) {
        if (!ok) {
            std::cerr << "[FAIL] test_bv_step2_preproc_and_gauss: " << msg << "\n";
            std::exit(1);
        }
    };

    // 1. Multi-equation mod-2^w Gaussian elimination (unique SAT solution + model check)
    {
        std::string errs;
        std::string out = run_smt(R"(
            (set-option :produce-models true)
            (set-option :model-check-mode true)
            (set-logic QF_BV)
            (declare-const x (_ BitVec 8))
            (declare-const y (_ BitVec 8))
            (declare-const z (_ BitVec 8))
            (assert (= (bvadd x (bvmul (_ bv2 8) y)) (_ bv11 8)))
            (assert (= (bvadd (bvmul (_ bv3 8) y) z) (_ bv20 8)))
            (assert (= (bvadd x z) (_ bv15 8)))
            (check-sat)
            (get-model)
        )", errs);
        chk(errs.empty(), errs.c_str());
        chk(out.find("sat\n") == 0, ("gauss sat got: " + out).c_str());
    }
    // 2. 2-adic parity contradiction: 2x + 4y = 1 (mod 2^8) -> UNSAT
    {
        std::string errs;
        std::string out = run_smt(R"(
            (set-logic QF_BV)
            (declare-const x (_ BitVec 8))
            (declare-const y (_ BitVec 8))
            (assert (= (bvadd (bvmul (_ bv2 8) x) (bvmul (_ bv4 8) y)) (_ bv1 8)))
            (check-sat)
        )", errs);
        chk(errs.empty(), errs.c_str());
        chk(out == "unsat\n", ("parity unsat got: " + out).c_str());
    }
    // 3. Concat / slice substitution & overlapping constant slice conflict
    {
        std::string errs;
        std::string out = run_smt(R"(
            (set-option :produce-models true)
            (set-option :model-check-mode true)
            (set-logic QF_BV)
            (declare-const x (_ BitVec 8))
            (declare-const y (_ BitVec 8))
            (declare-const z (_ BitVec 16))
            (assert (= (concat x y) #xabcd))
            (assert (= ((_ extract 15 8) z) x))
            (assert (= ((_ extract 7 0) z) y))
            (assert (= z #xabcd))
            (check-sat)
        )", errs);
        chk(errs.empty(), errs.c_str());
        chk(out == "sat\n", ("concat/slice sat got: " + out).c_str());

        errs.clear();
        out = run_smt(R"(
            (set-logic QF_BV)
            (declare-const w (_ BitVec 16))
            (assert (= ((_ extract 11 4) w) #xab))
            (assert (= ((_ extract 7 0) w) #xcd))
            (check-sat)
        )", errs);
        chk(errs.empty(), errs.c_str());
        chk(out == "unsat\n", ("slice overlap conflict got: " + out).c_str());

        errs.clear();
        out = run_smt(R"(
            (set-logic QF_BV)
            (declare-const b (_ BitVec 8))
            (assert (= ((_ zero_extend 8) b) #x0102))
            (check-sat)
        )", errs);
        chk(errs.empty(), errs.c_str());
        chk(out == "unsat\n", ("zext upper bits unsat got: " + out).c_str());
    }
    // 4. norm_diseq on 1-bit BV + additive cancellation on wider BV disequality
    {
        std::string errs;
        std::string out = run_smt(R"(
            (set-logic QF_BV)
            (declare-const a (_ BitVec 1))
            (declare-const b (_ BitVec 1))
            (declare-const x (_ BitVec 16))
            (declare-const y (_ BitVec 16))
            (assert (distinct a b))
            (assert (= a #b0))
            (assert (= b #b0))
            (check-sat)
        )", errs);
        chk(errs.empty(), errs.c_str());
        chk(out == "unsat\n", ("norm_diseq 1-bit got: " + out).c_str());

        errs.clear();
        out = run_smt(R"(
            (set-logic QF_BV)
            (declare-const x (_ BitVec 16))
            (declare-const y (_ BitVec 16))
            (assert (distinct (bvadd x y) (bvadd y x)))
            (check-sat)
        )", errs);
        chk(errs.empty(), errs.c_str());
        chk(out == "unsat\n", ("norm_diseq cancel got: " + out).c_str());
    }
    // 5. normalize_bv_mul (square grouping + constant fold) & normalize_bv_and (complement)
    {
        std::string errs;
        std::string out = run_smt(R"(
            (set-logic QF_BV)
            (declare-const x (_ BitVec 8))
            (declare-const y (_ BitVec 8))
            (assert (distinct (bvmul (bvmul x (_ bv3 8)) (bvmul (_ bv5 8) x))
                              (bvmul (bvmul x x) (_ bv15 8))))
            (check-sat)
        )", errs);
        chk(errs.empty(), errs.c_str());
        chk(out == "unsat\n", ("normalize_bv_mul got: " + out).c_str());

        errs.clear();
        out = run_smt(R"(
            (set-logic QF_BV)
            (declare-const x (_ BitVec 8))
            (declare-const y (_ BitVec 8))
            (assert (distinct (bvand (bvand x y) (bvnot x)) #x00))
            (check-sat)
        )", errs);
        chk(errs.empty(), errs.c_str());
        chk(out == "unsat\n", ("normalize_bv_and got: " + out).c_str());
    }
    // 6. Opt-in :pp-elim-bvudiv (including division-by-zero semantics)
    {
        std::string errs;
        std::string out = run_smt(R"(
            (set-option :pp-elim-bvudiv true)
            (set-option :produce-models true)
            (set-option :model-check-mode true)
            (set-logic QF_BV)
            (declare-const a (_ BitVec 8))
            (declare-const b (_ BitVec 8))
            (assert (= a (_ bv17 8)))
            (assert (= b (_ bv5 8)))
            (assert (= (bvudiv a b) (_ bv3 8)))
            (assert (= (bvurem a b) (_ bv2 8)))
            (check-sat)
            (push 1)
            (assert (= (bvudiv a (_ bv0 8)) (_ bv255 8)))
            (assert (= (bvurem a (_ bv0 8)) a))
            (check-sat)
            (pop 1)
            (push 1)
            (assert (distinct (bvudiv a (_ bv0 8)) (_ bv255 8)))
            (check-sat)
            (pop 1)
        )", errs);
        chk(errs.empty(), errs.c_str());
        chk(out == "sat\nsat\nunsat\n", ("elim_bvudiv got: " + out).c_str());
    }
    // 7. Direct unit tests for BvNormalize & BvPreproc::apply_elim_lambda
    {
        Theory th(Logics::value_of("QF_ABV"));
        std::string_view idx8[1] = {"8"};
        Sort* bv8 = th.get_sort("BitVec", idx8, {});
        Term* x = th.term(th.declare_fun("x", {}, bv8));
        Term* k5 = th.bitvec_const(BigInt(5), 8);
        Sort* s2[2] = {bv8, bv8};
        Term* body = th.term(th.get_function(smtlib::BVADD, s2), x, k5);
        TermVariable* iv = th.create_term_variable("i", bv8);
        Term* lam = th.lambda(std::span<TermVariable* const>(&iv, 1),
                              th.term(th.get_function(smtlib::BVADD, s2), iv, k5));
        Sort* sel_s[2] = {lam->sort(), bv8};
        Term* sel = th.term(th.get_function(smtlib::SELECT, sel_s), lam, x);
        std::vector<Term*> as{th.mk_eq(sel, body)};
        std::vector<bool> skip(1, false);
        chk(bv::BvPreproc::apply_elim_lambda(th, as, skip), "elim_lambda changed");
        chk(as[0]->is_application() && as[0]->as_app()->function()->name() == smtlib::EQUALS &&
            as[0]->as_app()->param(0) == body && as[0]->as_app()->param(1) == body,
            "elim_lambda beta reduced");
    }

    std::cout << "[PASS] test_bv_step2_preproc_and_gauss\n";
}

static void test_bv_step3_aig_abstract_and_sls() {
    auto chk = [](bool ok, const char* msg) {
        if (!ok) {
            std::cerr << "[FAIL] test_bv_step3_aig_abstract_and_sls: " << msg << "\n";
            std::exit(1);
        }
    };

    // 1. 2-level AIG rewriting rules (preserving XOR / ITE canonical shapes)
    {
        bv::AigMgr mgr;
        bv::AigLit x = mgr.mk_var();
        bv::AigLit y = mgr.mk_var();
        bv::AigLit z = mgr.mk_var();
        // ~(~x & y) & x == x
        chk(mgr.mk_and(mgr.mk_not(mgr.mk_and(mgr.mk_not(x), y)), x) == x, "neg-and subsumption 1");
        // x & ~(x & y) == x & ~y
        chk(mgr.mk_and(x, mgr.mk_not(mgr.mk_and(x, y))) == mgr.mk_and(x, mgr.mk_not(y)), "neg-and simplify");
        // (x & y) & (x & z) == (x & y) & z (no extra gate vs direct)
        chk(mgr.mk_and(mgr.mk_and(x, y), mgr.mk_and(x, z)) == mgr.mk_and(mgr.mk_and(x, y), z), "pos-pos subsumption");
        // (x & y) & ~(~x & z) == x & y
        chk(mgr.mk_and(mgr.mk_and(x, y), mgr.mk_not(mgr.mk_and(mgr.mk_not(x), z))) == mgr.mk_and(x, y), "pos-neg tautology");
        // ~(x & y) & ~(x & ~y) == ~x
        chk(mgr.mk_and(mgr.mk_not(mgr.mk_and(x, y)), mgr.mk_not(mgr.mk_and(x, mgr.mk_not(y)))) == mgr.mk_not(x),
            "neg-neg complement elimination");
        // XOR and ITE remain intact and non-trivial
        bv::AigLit xr = mgr.mk_xor(x, y);
        bv::AigLit it = mgr.mk_ite(x, y, z);
        chk(!bv::aig_is_const(xr) && !bv::aig_is_const(it), "xor/ite preserved");
    }

    // 2. Adaptive lazy multiplication + square multiplier path on wide BVs
    {
        struct CaptureErrLog : LogProxy {
            std::string errs;
            void log(int level, const std::string& msg) override {
                if (level <= 1) errs += msg + "\n";
            }
        } log;
        OptionMap opts(log, false);
        opts.set(":print-success", false);
        std::ostringstream out;
        HelixSolver solver(opts);
        SMTLIB2Parser parser(solver, opts, out);
        parser.parse_string(R"(
            (set-option :produce-models true)
            (set-option :model-check-mode true)
            (set-logic QF_BV)
            (declare-const a (_ BitVec 64))
            (declare-const b (_ BitVec 64))
            (assert (= a b))
            (assert (= (bvmul a b) (_ bv144 64)))
            (assert (bvugt a (_ bv0 64)))
            (assert (bvult a (_ bv100 64)))
            (check-sat)
        )");
        chk(log.errs.empty(), log.errs.c_str());
        chk(out.str() == "sat\n", ("wide sq mul got: " + out.str()).c_str());
    }

    // 3. Direct BvSls test covering extended ops (bvsdiv, bvsrem, bvsmod, repeat, overflow, bvashr, n-ary)
    {
        Theory th(Logics::value_of("QF_BV"));
        std::string_view idx8[1] = {"8"};
        Sort* bv8 = th.get_sort("BitVec", idx8, {});
        std::string_view idx2[1] = {"2"};
        Sort* s1[1] = {bv8};
        Sort* s2[2] = {bv8, bv8};
        Term* x = th.term(th.declare_fun("x", {}, bv8));
        Term* y = th.term(th.declare_fun("y", {}, bv8));
        Term* z = th.term(th.declare_fun("z", {}, bv8));
        Term* neg7 = th.bitvec_const(BigInt(249), 8); // -7
        Term* k3 = th.bitvec_const(BigInt(3), 8);
        Term* k1 = th.bitvec_const(BigInt(1), 8);
        Term* k2 = th.bitvec_const(BigInt(2), 8);
        std::vector<Term*> as;
        as.push_back(th.mk_eq(th.term(th.get_function(smtlib::BVSDIV, s2), x, k3), th.bitvec_const(BigInt(254), 8))); // x/3 = -2
        as.push_back(th.mk_eq(th.term(th.get_function(smtlib::BVSREM, s2), x, k3), th.bitvec_const(BigInt(255), 8))); // x srem 3 = -1 => x=-7
        as.push_back(th.mk_eq(th.term(th.get_function(smtlib::BVSMOD, s2), neg7, y), k2));
        as.push_back(th.mk_not(th.term(th.get_function(smtlib::BVUADDO, s2), y, k1)));
        as.push_back(th.mk_eq(th.term(th.get_function(smtlib::BVASHR, s2), x, k1), th.bitvec_const(BigInt(252), 8)));
        as.push_back(th.mk_eq(th.term(th.get_function_with_result(smtlib::REPEAT, idx2, nullptr, s1), z),
                              th.bitvec_const(BigInt(0x1212), 16)));
        bv::BvSls::ModelMap model;
        bool ok = bv::BvSls::try_solve(th, as, model, nullptr, 50000, 500);
        chk(ok, "BvSls solved extended ops formula");
        chk(model.at(x)->as_const()->as_bigint() == BigInt(249), "BvSls x == -7");
        chk(model.at(z)->as_const()->as_bigint() == BigInt(0x12), "BvSls z == 0x12");
    }

    std::cout << "[PASS] test_bv_step3_aig_abstract_and_sls\n";
}

static void test_bv_step4_quant_mbqi() {
    auto run_smt = [](const char* smt, std::string& errs) -> std::string {
        struct CaptureErrLog : LogProxy {
            std::string& e;
            explicit CaptureErrLog(std::string& err_ref) : e(err_ref) {}
            void log(int level, const std::string& msg) override {
                if (level <= 1) e += msg + "\n";
            }
        } log(errs);
        OptionMap opts(log, false);
        opts.set(":print-success", false);
        std::ostringstream out;
        HelixSolver solver(opts);
        SMTLIB2Parser parser(solver, opts, out);
        parser.parse_string(smt);
        return out.str();
    };
    auto chk = [](bool ok, const char* msg) {
        if (!ok) {
            std::cerr << "[FAIL] test_bv_step4_quant_mbqi: " << msg << "\n";
            std::exit(1);
        }
    };

    // 1. Array-sorted bound variable MBQI proving SAT cleanly
    {
        std::string errs;
        std::string out = run_smt(R"(
            (set-logic ABV)
            (declare-const c (_ BitVec 8))
            (declare-const a (Array (_ BitVec 8) (_ BitVec 8)))
            (assert (= a ((as const (Array (_ BitVec 8) (_ BitVec 8))) #x00)))
            (assert (= c #x05))
            (assert (forall ((b (Array (_ BitVec 8) (_ BitVec 8))) (i (_ BitVec 8)))
              (or (distinct b a) (= (select b i) #x00))))
            (check-sat)
        )", errs);
        chk(errs.empty(), errs.c_str());
        chk(out == "sat\n", ("array bound var MBQI sat got: " + out).c_str());
    }
    // 2. Array-sorted bound variable MBQI proving UNSAT cleanly
    {
        std::string errs;
        std::string out = run_smt(R"(
            (set-logic ABV)
            (assert (forall ((b (Array (_ BitVec 8) (_ BitVec 8))))
              (= (select b #x00) #x00)))
            (check-sat)
        )", errs);
        chk(errs.empty(), errs.c_str());
        chk(out == "unsat\n", ("array bound var MBQI unsat got: " + out).c_str());
    }
    // 3. U-sorted bound variable MBQI (both SAT and UNSAT)
    {
        std::string errs;
        std::string out = run_smt(R"(
            (set-logic UFBV)
            (declare-sort U 0)
            (declare-fun p (U) Bool)
            (declare-const x U)
            (assert (p x))
            (assert (forall ((u U)) (or (not (p u)) (p u))))
            (check-sat)
        )", errs);
        chk(errs.empty(), errs.c_str());
        chk(out == "sat\n", ("U bound var MBQI sat got: " + out).c_str());

        errs.clear();
        out = run_smt(R"(
            (set-logic UFBV)
            (declare-sort U 0)
            (declare-fun f (U) (_ BitVec 4))
            (declare-const u0 U)
            (assert (= (f u0) #x1))
            (assert (forall ((u U)) (distinct (f u) #x1)))
            (check-sat)
        )", errs);
        chk(errs.empty(), errs.c_str());
        chk(out == "unsat\n", ("U bound var MBQI unsat got: " + out).c_str());
    }
    // 4. ABV/316834-style nested array store/select quantifier
    {
        std::string errs;
        std::string out = run_smt(R"(
            (set-logic ABV)
            (declare-fun x9 () (_ BitVec 64))
            (declare-fun x11 () (Array (_ BitVec 64) (_ BitVec 1)))
            (declare-fun x12 () (_ BitVec 64))
            (declare-fun x14 () (_ BitVec 64))
            (declare-fun x15 () (Array (_ BitVec 64) (Array (_ BitVec 64) (_ BitVec 64))))
            (declare-fun x5 () (_ BitVec 64))
            (assert (= (_ bv0 64) (select (select x15 x5) (bvadd (_ bv4 64) x14))))
            (assert (= x11 ((as const (Array (_ BitVec 64) (_ BitVec 1))) (_ bv1 1))))
            (assert (forall ((x3 (Array (_ BitVec 64) (_ BitVec 64))) (x7 (_ BitVec 64)))
              (or (not (= (_ bv0 1) (select x11 x7)))
                  (not (= (select x3 (_ bv4 64)) x9))
                  (not (= (select (select (store x15 x7 x3) x9) (bvadd (_ bv4 64) x12)) (_ bv0 64))))))
            (check-sat)
        )", errs);
        chk(errs.empty(), errs.c_str());
        chk(out == "sat\n", ("nested array quant MBQI sat got: " + out).c_str());
    }
    // 5. Acyclic array DER chain
    {
        std::string errs;
        std::string out = run_smt(R"(
            (set-logic ABV)
            (declare-const target (Array (_ BitVec 8) (Array (_ BitVec 8) (_ BitVec 8))))
            (assert (forall ((a (Array (_ BitVec 8) (_ BitVec 8))) (b (_ BitVec 8)))
              (=> (and (= a (select target #x01)) (= b (select a #x02)))
                  (= b (select (select target #x01) #x02)))))
            (check-sat)
        )", errs);
        chk(errs.empty(), errs.c_str());
        chk(out == "sat\n", ("acyclic array DER got: " + out).c_str());
    }

    std::cout << "[PASS] test_bv_step4_quant_mbqi\n";
}

static void test_bv_step5_distinct_n_ite_and_ipasir_up() {
    auto run_smt = [](const char* smt, std::string& errs) -> std::string {
        struct CaptureErrLog : LogProxy {
            std::string& e;
            explicit CaptureErrLog(std::string& err_ref) : e(err_ref) {}
            void log(int level, const std::string& msg) override {
                if (level <= 1) e += msg + "\n";
            }
        } log(errs);
        OptionMap opts(log, false);
        opts.set(":print-success", false);
        std::ostringstream out;
        HelixSolver solver(opts);
        SMTLIB2Parser parser(solver, opts, out);
        parser.parse_string(smt);
        return out.str();
    };
    auto chk = [](bool ok, const char* msg) {
        if (!ok) {
            std::cerr << "[FAIL] test_bv_step5_distinct_n_ite_and_ipasir_up: " << msg << "\n";
            std::exit(1);
        }
    };

    // 1. Const-array store chain covering full 2-bit domain (SAT when all 4 indices distinct)
    {
        std::string errs;
        std::string out = run_smt(R"(
            (set-option :produce-models true)
            (set-option :model-check-mode true)
            (set-logic QF_ABV)
            (declare-const i0 (_ BitVec 2))
            (declare-const i1 (_ BitVec 2))
            (declare-const i2 (_ BitVec 2))
            (declare-const i3 (_ BitVec 2))
            (assert (= (store (store (store (store
                         ((as const (Array (_ BitVec 2) (_ BitVec 4))) #x0)
                         i0 #x1) i1 #x1) i2 #x1) i3 #x1)
                       ((as const (Array (_ BitVec 2) (_ BitVec 4))) #x1)))
            (check-sat)
        )", errs);
        chk(errs.empty(), errs.c_str());
        chk(out == "sat\n", ("distinct-n 2-bit sat got: " + out).c_str());
    }
    // 2. Const-array store chain with 4 indices forced to collide -> missing witness -> UNSAT
    {
        std::string errs;
        std::string out = run_smt(R"(
            (set-logic QF_ABV)
            (declare-const i0 (_ BitVec 2))
            (declare-const i1 (_ BitVec 2))
            (declare-const i2 (_ BitVec 2))
            (declare-const i3 (_ BitVec 2))
            (assert (= i0 i1))
            (assert (= (store (store (store (store
                         ((as const (Array (_ BitVec 2) (_ BitVec 4))) #x0)
                         i0 #x1) i1 #x1) i2 #x1) i3 #x1)
                       ((as const (Array (_ BitVec 2) (_ BitVec 4))) #x1)))
            (check-sat)
        )", errs);
        chk(errs.empty(), errs.c_str());
        chk(out == "unsat\n", ("distinct-n collision unsat got: " + out).c_str());
    }
    // 3. Native opaque ITE edge in UF congruence (no artificial ite=branch equalities)
    {
        std::string errs;
        std::string out = run_smt(R"(
            (set-logic QF_UFBV)
            (declare-sort U 0)
            (declare-fun f (U) U)
            (declare-const c Bool)
            (declare-const a U)
            (declare-const b U)
            (assert c)
            (assert (distinct (f (ite c a b)) (f a)))
            (check-sat)
        )", errs);
        chk(errs.empty(), errs.c_str());
        chk(out == "unsat\n", ("native opaque ITE UF congruence got: " + out).c_str());
    }
    // 4. IPASIR-UP transitivity + UF congruence chain on uninterpreted sort
    {
        std::string errs;
        std::string out = run_smt(R"(
            (set-logic QF_UFBV)
            (declare-sort U 0)
            (declare-fun g (U) U)
            (declare-const u0 U)
            (declare-const u1 U)
            (declare-const u2 U)
            (declare-const u3 U)
            (assert (= u0 u1))
            (assert (= u1 u2))
            (assert (= (g u0) u3))
            (assert (distinct (g u2) u3))
            (check-sat)
        )", errs);
        chk(errs.empty(), errs.c_str());
        chk(out == "unsat\n", ("IPASIR-UP trans+cong unsat got: " + out).c_str());
    }
    // 5. Incremental pure-BV check-sat followed by opaque array assertion must not call
    //    CaDiCaL add_observed_var() on previously eliminated (non-clean) variables.
    {
        std::string errs;
        std::string out = run_smt(R"(
            (set-option :produce-models true)
            (set-option :model-check-mode true)
            (set-logic QF_AUFBV)
            (declare-const b1 Bool)
            (declare-const b2 Bool)
            (declare-const b3 Bool)
            (declare-const x3_4 (_ BitVec 3))
            (declare-const x7_6 (_ BitVec 7))
            (declare-const x7_7 (_ BitVec 7))
            (declare-const x1_8 (_ BitVec 1))
            (declare-const a9 (Array (_ BitVec 7) (_ BitVec 1)))
            (declare-const a10 (Array (_ BitVec 7) (_ BitVec 1)))
            (declare-const a12 (Array (_ BitVec 7) Bool))
            (declare-const a13 (Array (_ BitVec 7) Bool))
            (assert (bvuge #b1 x1_8))
            (assert b3)
            (check-sat)
            (push 1)
            (assert (not b1))
            (check-sat)
            (push 1)
            (assert (= (bvudiv x7_6 x7_6) (concat x3_4 (_ bv0 4)) (bvshl x7_6 x7_7)))
            (check-sat)
            (pop 1)
            (assert b2)
            (check-sat)
            (pop 1)
            (assert (=> (distinct a13 a12) (distinct a10 a9)))
            (check-sat)
        )", errs);
        chk(errs.empty(), errs.c_str());
        chk(out == "sat\nsat\nunsat\nsat\nsat\n", ("incremental BV->AUFBV IPASIR-UP got: " + out).c_str());
    }

    std::cout << "[PASS] test_bv_step5_distinct_n_ite_and_ipasir_up\n";
}

static void test_bv_step6_sat_profiles_and_factory() {
    auto chk = [](bool ok, const char* msg) {
        if (!ok) {
            std::cerr << "[FAIL] test_bv_step6_sat_profiles_and_factory: " << msg << "\n";
            std::exit(1);
        }
    };
    auto run_smt = [](const char* smt, std::string& errs) -> std::string {
        struct CaptureErrLog : LogProxy {
            std::string& e;
            explicit CaptureErrLog(std::string& err_ref) : e(err_ref) {}
            void log(int level, const std::string& msg) override {
                if (level <= 1) e += msg + "\n";
            }
        } log(errs);
        OptionMap opts(log, false);
        opts.set(":print-success", false);
        std::ostringstream out;
        HelixSolver solver(opts);
        SMTLIB2Parser parser(solver, opts, out);
        parser.parse_string(smt);
        return out.str();
    };

    // Query backend availability flags safely.
    (void)has_kissat_backend();
    (void)has_cms_backend();
    chk(has_cadical_backend(), "CaDiCaL backend expected in this build");

    // Verify :sat-profile sat / unsat / default produce correct answers.
    for (const char* prof : {"default", "sat", "unsat"}) {
        std::string errs;
        std::string smt = std::string("(set-option :sat-profile ") + prof + R"()
            (set-logic QF_BV)
            (declare-const x (_ BitVec 8))
            (declare-const y (_ BitVec 8))
            (assert (= (bvadd x y) #x2a))
            (assert (bvult x #x10))
            (check-sat)
            (push 1)
            (assert (= x #x01))
            (assert (= y #x01))
            (check-sat)
            (pop 1)
        )";
        std::string out = run_smt(smt.c_str(), errs);
        chk(errs.empty(), errs.c_str());
        chk(out == "sat\nunsat\n", ("profile " + std::string(prof) + " got: " + out).c_str());
    }

    // Invalid backend throws SMTLIBException cleanly.
    {
        struct NullLog : LogProxy {
            void log(int, const std::string&) override {}
        } log;
        Theory th(Logics::value_of("QF_BV"));
        bool threw = false;
        try {
            (void)make_sat_solver("nonexistent_sat_backend", th, log, nullptr);
        } catch (const SMTLIBException&) {
            threw = true;
        }
        chk(threw, "unknown backend threw SMTLIBException");
    }

    std::cout << "[PASS] test_bv_step6_sat_profiles_and_factory\n";
}

static void test_cadical_lrat_and_bv_proofs() {
    auto chk = [](bool cond, const char* msg) {
        if (!cond) {
            std::cerr << "test_cadical_lrat_and_bv_proofs FAILED: " << msg << "\n";
            std::abort();
        }
    };
    if (!has_cadical_backend()) {
        std::cout << "[SKIP] test_cadical_lrat_and_bv_proofs (CaDiCaL unavailable)\n";
        return;
    }

    // 1. Direct CaDiCaL LRAT tracing on PHP(3,2) + negative tampering checks.
    {
        Theory th(Logics::value_of("QF_UF"));
        struct SilentLog : LogProxy { void log(int, const std::string&) override {} } log;
        auto sat = make_sat_solver("cadical", th, log, nullptr);
        chk(sat->supports_lrat_tracing(), "CaDiCaL must support LRAT tracing");
        chk(sat->enable_lrat_tracing(), "enable_lrat_tracing succeeds");
        int32_t v[3][2];
        for (int p = 0; p < 3; ++p)
            for (int h = 0; h < 2; ++h) v[p][h] = sat->new_var();
        for (int p = 0; p < 3; ++p) sat->add_clause({v[p][0], v[p][1]});
        for (int h = 0; h < 2; ++h)
            for (int p1 = 0; p1 < 3; ++p1)
                for (int p2 = p1 + 1; p2 < 3; ++p2) sat->add_clause({-v[p1][h], -v[p2][h]});
        chk(sat->solve() == SatSolver::UNSAT, "PHP(3,2) is UNSAT");
        std::string lrat = sat->extract_lrat_proof();
        chk(!lrat.empty(), "LRAT proof text must be non-empty");
        std::string err;
        LratStats st;
        chk(verify_lrat_indexed(sat->traced_original_clauses(), lrat, {}, err, &st),
            ("PHP(3,2) LRAT verification failed: " + err).c_str());
        chk(st.concluded_empty && st.added_steps > 0, "PHP(3,2) must derive empty clause");

        // Negative: tampered antecedent / missing conclusion must fail.
        chk(!verify_lrat_indexed(sat->traced_original_clauses(), "100 0 999999 0\n", {}, err),
            "Bogus LRAT antecedent must fail");
        chk(!verify_lrat_indexed(sat->traced_original_clauses(), "", {}, err),
            "Empty LRAT proof without empty original clause must fail");
        chk(!verify_lrat_text({{1}, {-1}}, "3 1 0 1 0\n", {}, err),
            "LRAT proof without empty clause derivation must fail");
    }

    // 2. End-to-end HelixSolver QF_BV with :proof-format lrat (no BvToInt fallback!).
    auto check_bv_lrat = [&](const char* name, const std::string& smt) {
        struct CaptureErrLog : LogProxy {
            std::string errs;
            void log(int level, const std::string& msg) override {
                if (level <= 1) errs += msg + "\n";
            }
        } log;
        OptionMap opts(log);
        std::ostringstream out;
        HelixSolver solver(opts);
        SMTLIB2Parser parser(solver, opts, out);
        chk(parser.parse_string(smt) == 0, name);
        chk(log.errs.empty(), (std::string(name) + " errors: " + log.errs).c_str());
        chk(out.str().find("unsat") != std::string::npos, (std::string(name) + " expected unsat").c_str());
        chk(solver.bv_theory() && solver.bv_theory()->lrat_mode(), (std::string(name) + " must use BvTheory LRAT").c_str());
        std::string err;
        LratStats st;
        chk(verify_lrat_indexed(solver.bv_theory()->traced_original_clauses(),
                                solver.bv_theory()->last_lrat_proof(),
                                solver.bv_theory()->last_sat_assumptions(),
                                err, &st),
            (std::string(name) + " LRAT verify failed: " + err).c_str());
        chk(st.concluded_empty || st.concluded_assumptions, name);
    };

    check_bv_lrat(
        "qfbv-lrat-bvmul-comm",
        "(set-option :produce-proofs true)\n"
        "(set-option :proof-check-mode true)\n"
        "(set-option :proof-format lrat)\n"
        "(set-logic QF_BV)\n"
        "(declare-const x (_ BitVec 8))\n"
        "(declare-const y (_ BitVec 8))\n"
        "(assert (not (= (bvmul x y) (bvmul y x))))\n"
        "(check-sat)\n");

    check_bv_lrat(
        "qfbv-lrat-bvudiv-bvurem",
        "(set-option :produce-proofs true)\n"
        "(set-option :proof-check-mode true)\n"
        "(set-option :proof-format lrat)\n"
        "(set-logic QF_BV)\n"
        "(declare-const a (_ BitVec 8))\n"
        "(declare-const b (_ BitVec 8))\n"
        "(assert (not (= b #x00)))\n"
        "(assert (not (= (bvadd (bvmul b (bvudiv a b)) (bvurem a b)) a)))\n"
        "(check-sat)\n");

    check_bv_lrat(
        "qfbv-lrat-incremental-assumptions",
        "(set-option :produce-proofs true)\n"
        "(set-option :proof-check-mode true)\n"
        "(set-option :proof-format lrat)\n"
        "(set-logic QF_BV)\n"
        "(declare-const a (_ BitVec 8))\n"
        "(declare-const b (_ BitVec 8))\n"
        "(assert (= (bvadd a b) #x0f))\n"
        "(push 1)\n"
        "(assert (= a #x03))\n"
        "(check-sat)\n"
        "(pop 1)\n"
        "(check-sat-assuming ((= a #x05) (= b #x05)))\n");

    // Verify early false assertion still emits a valid LRAT proof.
    check_bv_lrat(
        "qfbv-lrat-const-false",
        "(set-option :produce-proofs true)\n"
        "(set-option :proof-check-mode true)\n"
        "(set-option :proof-format lrat)\n"
        "(set-logic QF_BV)\n"
        "(assert (= #x01 #x02))\n"
        "(check-sat)\n");

    std::cout << "[PASS] test_cadical_lrat_and_bv_proofs\n";
}

static void test_bv_to_int_model_reconstruction() {
    auto chk = [](bool cond, const char* msg) {
        if (!cond) {
            std::cerr << "FAIL: " << msg << "\n";
            std::exit(1);
        }
    };
    auto solve_with_log = [](const std::string& script, std::string& out_err) -> std::string {
        std::ostringstream out, err;
        DefaultLogger logger;
        logger.set_loglevel(LogProxy::LOGLEVEL_ERROR);
        OptionMap opts(logger, false);
        HelixSolver solver(opts);
        SMTLIB2Parser parser(solver, opts, out);
        std::istringstream in(script);
        // Capture any error messages from solver by inspecting solver output / checking separately.
        parser.parse_stream(in);
        out_err = err.str();
        return out.str();
    };
    auto check_model_has_no_placeholder = [&](const std::string& output, const char* name) {
        chk(output.find("(as @") == std::string::npos, (std::string(name) + " leaked placeholder: " + output).c_str());
        chk(output.find("@bv") == std::string::npos, (std::string(name) + " leaked internal @bv symbol: " + output).c_str());
        chk(output.find("error") == std::string::npos, (std::string(name) + " reported error: " + output).c_str());
    };
    auto check_assertions_via_api = [&](const std::string& logic, const std::string& body,
                                        const std::vector<std::string>& checks, const char* name) {
        DefaultLogger logger;
        logger.set_loglevel(LogProxy::LOGLEVEL_ERROR);
        OptionMap opts(logger, false);
        opts.set(":produce-proofs", true);
        opts.set(":produce-interpolants", true);
        opts.set(":produce-models", true);
        opts.set(":model-check-mode", true);
        HelixSolver solver(opts);
        SMTLIB2Parser parser(solver, opts, std::cerr);
        solver.set_logic(logic);
        std::istringstream in(body);
        parser.parse_stream(in);
        chk(solver.check_sat() == LBool::SAT, (std::string(name) + " expected sat").c_str());
        std::string model_str = solver.get_model_string();
        check_model_has_no_placeholder(model_str, name);
        for (const auto& c : checks) {
            Term* t = parser.parse_term_from_string(c);
            auto vals = solver.get_value(std::span<Term* const>(&t, 1));
            chk(vals.size() == 1 && vals[0].value == solver.theory().true_term(),
                (std::string(name) + " check failed: " + c + " -> " +
                 (vals.empty() ? "<empty>" : vals[0].value->to_string()) +
                 "\nmodel:\n" + model_str).c_str());
        }
    };

    // 1. QF_BV with proofs + interpolants (forces bv_to_int fallback)
    {
        std::string err;
        std::string out = solve_with_log(
            "(set-option :produce-proofs true)\n"
            "(set-option :produce-interpolants true)\n"
            "(set-option :produce-models true)\n"
            "(set-option :model-check-mode true)\n"
            "(set-logic QF_BV)\n"
            "(declare-const a (_ BitVec 16))\n"
            "(declare-const b (_ BitVec 16))\n"
            "(assert (= a #x0064))\n"
            "(assert (= (bvadd a b) #x00b1))\n"
            "(assert (not (bvuaddo a b)))\n"
            "(check-sat)\n"
            "(get-value (a b (bvadd a b) (bvuaddo a b) (bv2nat b)))\n"
            "(get-model)\n",
            err);
        check_model_has_no_placeholder(out, "qfbv-bv2int-basic");
        chk(out.find("sat") != std::string::npos, "qfbv-bv2int-basic sat");
        chk(out.find("77") != std::string::npos, ("qfbv-bv2int-basic missing 77: " + out).c_str());
    }

    // 2. Comprehensive BV operators + conversions + overflow predicates + w=1
    check_assertions_via_api(
        "QF_BV",
        "(declare-const x (_ BitVec 8))\n"
        "(declare-const y (_ BitVec 8))\n"
        "(declare-const z (_ BitVec 8))\n"
        "(declare-const b1 (_ BitVec 1))\n"
        "(assert (= x #x0f))\n"
        "(assert (= y #x03))\n"
        "(assert (= z (bvand x #x3c)))\n"
        "(assert (= b1 #b1))\n"
        "(assert (not (= x y)))\n",
        {
            "(= x #x0f)",
            "(= y #x03)",
            "(= z #x0c)",
            "(= (bvadd x y) #x12)",
            "(= (bvsub x y) #x0c)",
            "(= (bvmul x y) #x2d)",
            "(= (bvudiv x y) #x05)",
            "(= (bvurem x y) #x00)",
            "(= (bvudiv x #x00) #xff)",
            "(= (bvurem x #x00) #x0f)",
            "(= (bvsdiv #xf6 #x03) #xfd)",
            "(= (bvsrem #xf6 #x03) #xff)",
            "(= (bvsmod #xf6 #x03) #x02)",
            "(= (bvsdiv #x05 #x00) #xff)",
            "(= (bvsdiv #xfb #x00) #x01)",
            "(= (bvor x y) #x0f)",
            "(= (bvxor x y) #x0c)",
            "(= (bvnand x y) #xfc)",
            "(= (bvnor x y) #xf0)",
            "(= (bvxnor x y) #xf3)",
            "(= (bvcomp x x) #b1)",
            "(= (bvcomp x y) #b0)",
            "(= (bvshl y #x02) #x0c)",
            "(= (bvlshr x #x02) #x03)",
            "(= (bvashr #xf0 #x02) #xfc)",
            "(= ((_ extract 3 0) x) #xf)",
            "(= (concat y x) #x030f)",
            "(= ((_ zero_extend 4) y) #x003)",
            "(= ((_ sign_extend 4) #x8) #xf8)",
            "(= ((_ repeat 2) #x3) #x33)",
            "(= ((_ rotate_left 4) x) #xf0)",
            "(= ((_ rotate_right 4) x) #xf0)",
            "(bvult y x)",
            "(bvslt #xf0 x)",
            "(not (bvuaddo x y))",
            "(bvuaddo #xff #x01)",
            "(bvusubo y x)",
            "(bvsaddo #x7f #x01)",
            "(bvssubo #x80 #x01)",
            "(bvumulo #x20 #x10)",
            "(bvsmulo #x40 #x02)",
            "(bvsdivo #x80 #xff)",
            "(bvnego #x80)",
            "(bvnego b1)",
            "(bvsaddo b1 b1)",
            "(bvsmulo b1 b1)",
            "(bvsdivo b1 b1)",
            "(= (bvsdiv b1 b1) #b1)",
            "(= (bv2nat x) 15)",
            "(= (ubv_to_int x) 15)",
            "(= (sbv_to_int #xff) (- 1))",
            "(= ((_ int_to_bv 8) 258) #x02)",
            "(= ((_ nat2bv 8) 258) #x02)",
        },
        "qfbv-bv2int-ops");

    // 2b. Mixed BV + Int (ALL logic) with proofs + interpolants
    check_assertions_via_api(
        "ALL",
        "(declare-const n Int)\n"
        "(declare-const a (_ BitVec 8))\n"
        "(declare-const b (_ BitVec 8))\n"
        "(assert (= n 258))\n"
        "(assert (= a ((_ int_to_bv 8) n)))\n"
        "(assert (= (ubv_to_int b) (+ (ubv_to_int a) 10)))\n",
        {
            "(= n 258)",
            "(= a #x02)",
            "(= b #x0c)",
            "(= (sbv_to_int b) 12)",
        },
        "all-bv2int-mixed");

    // 3. Incremental push/pop + distinct on small bitwidth
    {
        DefaultLogger logger;
        logger.set_loglevel(LogProxy::LOGLEVEL_ERROR);
        OptionMap opts(logger, false);
        opts.set(":produce-proofs", true);
        opts.set(":produce-interpolants", true);
        opts.set(":produce-models", true);
        HelixSolver solver(opts);
        SMTLIB2Parser parser(solver, opts, std::cerr);
        solver.set_logic("QF_BV");
        std::istringstream in(
            "(declare-const a (_ BitVec 2))\n"
            "(declare-const b (_ BitVec 2))\n"
            "(declare-const c (_ BitVec 2))\n"
            "(assert (distinct a b c))\n");
        parser.parse_stream(in);
        solver.push();
        solver.assert_term(parser.parse_term_from_string("(= a #b01)"));
        solver.assert_term(parser.parse_term_from_string("(= b #b10)"));
        chk(solver.check_sat() == LBool::SAT, "qfbv-bv2int-push sat");
        check_model_has_no_placeholder(solver.get_model_string(), "qfbv-bv2int-push");
        Term* d1 = parser.parse_term_from_string("(and (= a #b01) (= b #b10) (distinct a b c))");
        chk(solver.get_value(std::span<Term* const>(&d1, 1))[0].value == solver.theory().true_term(),
            "qfbv-bv2int-push value check");
        solver.pop();
        solver.assert_term(parser.parse_term_from_string("(= a #b11)"));
        chk(solver.check_sat() == LBool::SAT, "qfbv-bv2int-pop sat");
        check_model_has_no_placeholder(solver.get_model_string(), "qfbv-bv2int-pop");
        Term* d2 = parser.parse_term_from_string("(and (= a #b11) (distinct a b c))");
        chk(solver.get_value(std::span<Term* const>(&d2, 1))[0].value == solver.theory().true_term(),
            "qfbv-bv2int-pop value check");
    }

    // 4. QF_ABV with proofs + interpolants (arrays + nested arrays)
    check_assertions_via_api(
        "QF_ABV",
        "(declare-const arr (Array (_ BitVec 8) (_ BitVec 8)))\n"
        "(declare-const arr2 (Array (_ BitVec 4) (Array (_ BitVec 4) (_ BitVec 8))))\n"
        "(declare-const k (_ BitVec 8))\n"
        "(declare-const v (_ BitVec 8))\n"
        "(assert (= k #x05))\n"
        "(assert (= (select arr k) #x2a))\n"
        "(assert (= (select (store arr #x01 v) #x01) #x09))\n"
        "(assert (= (select (select arr2 #x2) #x3) #x77))\n",
        {
            "(= (select arr #x05) #x2a)",
            "(= v #x09)",
            "(= (select (store arr #x01 v) #x01) #x09)",
            "(= (select (select arr2 #x2) #x3) #x77)",
        },
        "qfabv-bv2int-arrays");

    // 5. QF_UFBV / QF_AUFBV with proofs + interpolants (incl. array-returning UF + distinct arrays)
    check_assertions_via_api(
        "QF_AUFBV",
        "(declare-fun f ((_ BitVec 8)) (_ BitVec 8))\n"
        "(declare-fun p ((_ BitVec 8)) Bool)\n"
        "(declare-fun g ((Array (_ BitVec 8) (_ BitVec 8))) (_ BitVec 8))\n"
        "(declare-fun h ((_ BitVec 8)) (Array (_ BitVec 8) (_ BitVec 8)))\n"
        "(declare-const x (_ BitVec 8))\n"
        "(declare-const y (_ BitVec 8))\n"
        "(declare-const m (Array (_ BitVec 8) (_ BitVec 8)))\n"
        "(declare-const m2 (Array (_ BitVec 8) (_ BitVec 8)))\n"
        "(assert (= x #x04))\n"
        "(assert (= (f x) #x0b))\n"
        "(assert (= (f (bvadd x #x01)) y))\n"
        "(assert (= y #x0c))\n"
        "(assert (p x))\n"
        "(assert (not (p (bvadd x #x01))))\n"
        "(assert (= (g m) #x33))\n"
        "(assert (= (select m #x02) #x44))\n"
        "(assert (= (select (h x) #x01) #x55))\n"
        "(assert (distinct m m2))\n",
        {
            "(= x #x04)",
            "(= (f x) #x0b)",
            "(= (f #x05) #x0c)",
            "(p #x04)",
            "(not (p #x05))",
            "(= (g m) #x33)",
            "(= (select m #x02) #x44)",
            "(= (select (h #x04) #x01) #x55)",
            "(distinct m m2)",
        },
        "qfaufbv-bv2int-uf");

    // 6. Nested BV-array UNSAT soundness check under bv_to_int (regression for lift_array SELECT)
    {
        DefaultLogger logger;
        logger.set_loglevel(LogProxy::LOGLEVEL_ERROR);
        OptionMap opts(logger, false);
        opts.set(":produce-proofs", true);
        opts.set(":produce-interpolants", true);
        HelixSolver solver(opts);
        SMTLIB2Parser parser(solver, opts, std::cerr);
        solver.set_logic("QF_ABV");
        std::istringstream in(
            "(declare-const arr2 (Array (_ BitVec 4) (Array (_ BitVec 4) (_ BitVec 8))))\n"
            "(declare-const inner (Array (_ BitVec 4) (_ BitVec 8)))\n"
            "(assert (= (select (select arr2 #x2) #x3) #x77))\n"
            "(assert (= (select arr2 #x2) inner))\n"
            "(assert (not (= (select inner #x3) #x77)))\n");
        parser.parse_stream(in);
        chk(solver.check_sat() == LBool::UNSAT, "qfabv-nested-select-unsat");
    }

    // 7. Randomized QF_BV with proofs + interpolants + model-check-mode
    {
        std::mt19937 rng(0xBADC0DEu);
        for (int trial = 0; trial < 20; ++trial) {
            uint32_t a_val = rng() % 256;
            uint32_t b_val = rng() % 256;
            uint32_t sum = (a_val + b_val) & 0xffu;
            uint32_t xr = a_val ^ b_val;
            uint32_t mask = a_val & 0x5au;
            std::ostringstream body;
            body << "(declare-const a (_ BitVec 8))\n"
                 << "(declare-const b (_ BitVec 8))\n"
                 << "(declare-const c (_ BitVec 8))\n"
                 << "(assert (= (bvadd a b) (_ bv" << sum << " 8)))\n"
                 << "(assert (= (bvxor a b) (_ bv" << xr << " 8)))\n"
                 << "(assert (= c (bvand a (_ bv90 8))))\n"
                 << "(assert (= a (_ bv" << a_val << " 8)))\n";
            check_assertions_via_api(
                "QF_BV", body.str(),
                {
                    "(= a (_ bv" + std::to_string(a_val) + " 8))",
                    "(= b (_ bv" + std::to_string(b_val) + " 8))",
                    "(= c (_ bv" + std::to_string(mask) + " 8))",
                },
                "qfbv-bv2int-rand");
        }
    }

    std::cout << "[PASS] test_bv_to_int_model_reconstruction\n";
}

static void test_bv_qfabv_perf_regressions() {
    auto chk = [](bool c, const char* msg) {
        if (!c) {
            std::cerr << "FAIL [qfabv_perf]: " << msg << "\n";
            std::exit(1);
        }
    };
    auto run_smt = [&chk](const std::string& smt) {
        struct CaptureErrLog : LogProxy {
            std::string errs;
            void log(int level, const std::string& msg) override {
                if (level <= 1) errs += msg + "\n";
            }
        } log;
        OptionMap opts(log);
        std::ostringstream out;
        HelixSolver solver(opts);
        SMTLIB2Parser parser(solver, opts, out);
        parser.parse_string(smt);
        chk(log.errs.empty(), log.errs.c_str());
        return out.str();
    };

    // 1. canonicalize_opaque memoization: depth-40 shared ite(c, store(A, i, v), A) DAG + push/pop
    {
        std::ostringstream smt;
        smt << "(set-option :print-success false)\n"
            << "(set-option :produce-models true)\n"
            << "(set-option :model-check-mode true)\n"
            << "(set-logic QF_ABV)\n"
            << "(declare-const a0 (Array (_ BitVec 8) (_ BitVec 8)))\n";
        for (int i = 1; i <= 40; ++i) {
            smt << "(declare-const c" << i << " Bool)\n"
                << "(declare-const a" << i << " (Array (_ BitVec 8) (_ BitVec 8)))\n"
                << "(assert (= a" << i << " (ite c" << i << " (store a" << (i - 1)
                << " (_ bv" << i << " 8) (_ bv" << (i + 1) << " 8)) a" << (i - 1) << ")))\n";
        }
        smt << "(push 1)\n"
            << "(assert c40)\n"
            << "(assert (distinct (select a40 (_ bv40 8)) (_ bv41 8)))\n"
            << "(check-sat)\n"
            << "(pop 1)\n"
            << "(assert (not c40))\n"
            << "(assert (= (select a40 (_ bv40 8)) (_ bv99 8)))\n"
            << "(check-sat)\n";
        std::string res = run_smt(smt.str());
        chk(res == "unsat\nsat\n", ("opaque_cache_ depth-40 DAG push/pop got: " + res).c_str());
    }

    // 2. bvand contiguous mask -> concat/extract enables 32/64-bit bvmul sharing regardless of eq order
    {
        for (int flip = 0; flip < 2; ++flip) {
            std::string lhs = "(bvadd z (concat #x00000000 (bvmul x5451 ((_ extract 31 0) x5446))))";
            std::string rhs = "(bvadd z (bvand #x00000000ffffffff m64))";
            if (flip) std::swap(lhs, rhs);
            std::string smt =
                "(set-option :print-success false)\n"
                "(set-logic QF_BV)\n"
                "(declare-const x5451 (_ BitVec 32))\n"
                "(declare-const x5446 (_ BitVec 64))\n"
                "(declare-const z (_ BitVec 64))\n"
                "(define-const m64 (_ BitVec 64) (bvmul x5446 (bvand #x00000000ffffffff "
                "(concat (ite (= #b1 ((_ extract 31 31) x5451)) #xffffffff #x00000000) x5451))))\n"
                "(assert (not (= " + lhs + " " + rhs + ")))\n"
                "(check-sat)\n";
            std::string res = run_smt(smt);
            chk(res == "unsat\n", "bvand contiguous mask bvmul sharing unsat");
        }
        // High and middle contiguous masks (SAT + model-check-mode)
        std::string smt_masks = R"(
            (set-option :print-success false)
            (set-option :produce-models true)
            (set-option :model-check-mode true)
            (set-logic QF_BV)
            (declare-const x (_ BitVec 32))
            (declare-const y (_ BitVec 32))
            (assert (= (bvand #xffff0000 x) #x12340000))
            (assert (= (bvand #x00ffff00 y) #x00abcd00))
            (assert (= ((_ extract 15 8) y) #xcd))
            (check-sat)
        )";
        chk(run_smt(smt_masks) == "sat\n", "bvand hi/mid contiguous masks sat");
    }

    // 3. Wide 1024-bit bvudiv lazy abstraction (core boundary lemmas + nested SAT without blasting)
    {
        std::string smt = R"(
            (set-option :print-success false)
            (set-option :produce-models true)
            (set-option :model-check-mode true)
            (set-logic QF_ABV)
            (declare-const a (_ BitVec 1024))
            (declare-const b (_ BitVec 1024))
            (push 1)
            (assert (distinct b (_ bv0 1024)))
            (assert (bvugt (bvudiv a b) a))
            (check-sat)
            (pop 1)
            (push 1)
            (assert (bvult a b))
            (assert (distinct (bvudiv a b) (_ bv0 1024)))
            (check-sat)
            (pop 1)
            (declare-const c (_ BitVec 128))
            (declare-const d (_ BitVec 128))
            (declare-const e (_ BitVec 128))
            (declare-const idx (_ BitVec 128))
            (declare-const arr (Array (_ BitVec 128) (_ BitVec 128)))
            (assert (distinct (bvudiv (bvudiv (bvudiv c d) (bvudiv c e)) (bvudiv d e))
                              (select arr idx)))
            (check-sat)
        )";
        chk(run_smt(smt) == "unsat\nunsat\nsat\n", "wide bvudiv abstraction unsat+sat");
    }

    std::cout << "[PASS] test_bv_qfabv_perf_regressions\n";
}

static void test_bv_qfbv_perf_regressions() {
    auto chk = [](bool c, const char* msg) {
        if (!c) {
            std::cerr << "FAIL [qfbv_perf]: " << msg << "\n";
            std::exit(1);
        }
    };
    auto run_smt = [&chk](const std::string& smt) {
        struct CaptureErrLog : LogProxy {
            std::string errs;
            void log(int level, const std::string& msg) override {
                if (level <= 1) errs += msg + "\n";
            }
        } log;
        OptionMap opts(log);
        std::ostringstream out;
        HelixSolver solver(opts);
        SMTLIB2Parser parser(solver, opts, out);
        parser.parse_string(smt);
        chk(log.errs.empty(), log.errs.c_str());
        return out.str();
    };

    // 1. Ring identities with non-constant bvshl, bvnot, and bvneg (Noetzli 32-bit family)
    {
        std::string smt = R"(
            (set-option :print-success false)
            (set-option :produce-models true)
            (set-option :model-check-mode true)
            (set-logic QF_BV)
            (declare-const x1 (_ BitVec 32))
            (declare-const x2 (_ BitVec 32))
            (push 1)
            (assert (not (= (bvshl (bvmul x2 x1) (bvshl x2 x2)) (bvmul (bvshl x2 (bvshl x2 x2)) x1))))
            (check-sat)
            (pop 1)
            (push 1)
            (assert (not (= (bvadd (bvneg x1) (bvmul x2 x1)) (bvmul (bvnot (bvneg x2)) x1))))
            (check-sat)
            (pop 1)
            (push 1)
            (assert (not (= (bvadd (bvmul x1 x1) x1) (bvneg (bvmul (bvnot x1) x1)))))
            (check-sat)
            (pop 1)
            (push 1)
            (assert (not (= (bvmul x2 (bvadd (bvshl x1 x1) x1)) (bvmul (bvadd (bvshl x2 x1) x2) x1))))
            (check-sat)
            (pop 1)
            (push 1)
            (assert (not (= (bvor x1 (bvmul (bvneg x2) x2)) (bvor (bvneg (bvmul x2 x2)) x1))))
            (check-sat)
            (pop 1)
            (push 1)
            ; Non-equivalent SAT guard: shifting by different amounts must NOT falsely prove unsat
            (assert (not (= (bvshl (bvmul x1 x2) x1) (bvshl (bvmul x1 x2) x2))))
            (check-sat)
            (pop 1)
        )";
        std::string res = run_smt(smt);
        chk(res == "unsat\nunsat\nunsat\nunsat\nunsat\nsat\n",
            ("Noetzli bvshl/bvnot/bvneg ring identities got: " + res).c_str());
    }

    // 2. Bounded AND/OR flattening + shared embedded_constraints memo on deep 500-node DAG chain
    {
        std::ostringstream smt;
        smt << "(set-option :print-success false)\n"
            << "(set-option :produce-models true)\n"
            << "(set-option :model-check-mode true)\n"
            << "(set-logic QF_BV)\n"
            << "(declare-const p0 Bool)\n";
        for (int i = 1; i <= 500; ++i) {
            smt << "(declare-const p" << i << " Bool)\n"
                << "(define-fun a" << i << " () Bool (and "
                << (i == 1 ? "p0" : ("a" + std::to_string(i - 1))) << " p" << i << "))\n"
                << "(define-fun o" << i << " () Bool (or "
                << (i == 1 ? "p0" : ("o" + std::to_string(i - 1))) << " p" << i << "))\n";
        }
        smt << "(assert a500)\n(assert o500)\n(check-sat)\n";
        chk(run_smt(smt.str()) == "sat\n", "deep 500-node AND/OR DAG chain sat");
    }

    // 3. EQUALS structure-preserving BVADD cancellation, (= (+ C1 X) (+ C2 Y)), EQUAL_ITE_SAME/DIS,
    //    NOT_EQUAL_BV1_BOOL, ROTATE_LEFT/RIGHT, and non-splitting CONCAT vs BVADD
    {
        std::string smt = R"(
            (set-option :print-success false)
            (set-option :produce-models true)
            (set-option :model-check-mode true)
            (set-logic QF_BV)
            (declare-const a (_ BitVec 16))
            (declare-const b (_ BitVec 16))
            (declare-const c (_ BitVec 16))
            (declare-const d (_ BitVec 32))
            (declare-const bit1 (_ BitVec 1))
            (declare-const flag Bool)
            ; Structure-preserving BVADD cancellation with constant folding across =
            (push 1)
            (define-const s (_ BitVec 32) (bvadd #x0000002e d))
            (define-const x (_ BitVec 32) (bvadd #xffffffd6 (concat #x0000 a)))
            (assert (= (bvadd x s) (bvadd (concat #x0000 b) s)))
            (assert (not (= x (concat #x0000 b))))
            (check-sat)
            (pop 1)
            ; EQUAL_ITE_SAME + EQUAL_ITE_DIS + NOT_EQUAL_BV1_BOOL + ROTATE_LEFT/RIGHT
            (push 1)
            (assert (= (ite flag #x0000 a) #x0000))
            (assert (= (ite flag #x0001 b) #x0000))
            (assert (not (= bit1 #b0)))
            (assert (= ((_ rotate_left 4) ((_ rotate_right 4) c)) c))
            (assert (= (concat #x0000 c) (bvadd d #xffffffca)))
            (check-sat)
            (pop 1)
        )";
        std::string res = run_smt(smt);
        chk(res == "unsat\nsat\n", ("EQUALS/ITE/BV1/ROTATE regressions got: " + res).c_str());
    }

    // 4. Majority-gate BitBlaster (bv_add, bv_sub, bv_mul, bv_ult) + 128-bit constant bvmul
    {
        // Exhaustive 4-bit verification of bv_add, bv_sub, bv_mul, bv_ult through AigCnfEncoder::match_maj
        std::string smt = R"(
            (set-option :print-success false)
            (set-option :produce-models true)
            (set-option :model-check-mode true)
            (set-logic QF_BV)
            (declare-const x (_ BitVec 4))
            (declare-const y (_ BitVec 4))
            (push 1)
            ; Check bvadd/bvsub roundtrip & bvult antisymmetry
            (assert (or (distinct (bvsub (bvadd x y) y) x)
                        (and (bvult x y) (bvult y x))
                        (and (bvult x y) (= x y))
                        (and (not (bvult x y)) (not (bvult y x)) (distinct x y))))
            (check-sat)
            (pop 1)
            (push 1)
            ; 128-bit constant multiplication (direct bit-blast, exact model)
            (declare-const k (_ BitVec 64))
            (assert (= ((_ extract 127 64) (bvmul (concat #x0000000000000000 k)
                                                  #x00000000000000006a4d2b1987654321))
                       #x0000000000000001))
            (check-sat)
            (pop 1)
        )";
        std::string res = run_smt(smt);
        chk(res == "unsat\nsat\n", ("majority bitblaster + 128-bit const bvmul got: " + res).c_str());
    }

    std::cout << "[PASS] test_bv_qfbv_perf_regressions\n";
}

static void test_bv_qfabv_perf_regressions_r2() {
    auto chk = [](bool cond, const char* msg) {
        if (!cond) {
            std::cerr << "FAIL [test_bv_qfabv_perf_regressions_r2]: " << msg << "\n";
            std::abort();
        }
    };
    auto run_smt = [&](const std::string& smt) -> std::string {
        struct CaptureErrLog : LogProxy {
            std::string errs;
            void log(int level, const std::string& msg) override {
                if (level <= LOGLEVEL_ERROR) errs += msg + "\n";
            }
        } log;
        OptionMap opts(log);
        std::ostringstream out;
        HelixSolver solver(opts);
        SMTLIB2Parser parser(solver, opts, out);
        parser.parse_string(smt);
        chk(log.errs.empty(), ("unexpected solver error: " + log.errs).c_str());
        return out.str();
    };

    // 1. Deep binary AND chain with duplicate conjuncts inside a large let (O(N) bounded flattening + let cache)
    {
        std::ostringstream ss;
        ss << "(set-option :print-success false)\n"
           << "(set-option :produce-models true)\n"
           << "(set-option :model-check-mode true)\n"
           << "(set-logic QF_ABV)\n"
           << "(declare-const arr (Array (_ BitVec 32) (_ BitVec 8)))\n"
           << "(assert (let (";
        for (int i = 0; i < 120; ++i) {
            ss << "(v" << i << " (select arr (_ bv" << i << " 32))) ";
        }
        ss << ") ";
        for (int i = 0; i < 120; ++i) {
            ss << "(and (= v" << i << " (_ bv" << (i & 7) << " 8)) ";
            if (i % 10 == 0) ss << "(and (= v0 (_ bv0 8)) ";
        }
        ss << "true";
        for (int i = 0; i < 120; ++i) {
            ss << ")";
            if (i % 10 == 0) ss << ")";
        }
        ss << "))\n(check-sat)\n";
        std::string res = run_smt(ss.str());
        chk(res == "sat\n", ("deep let+AND chain got: " + res).c_str());
    }

    // 2. Long linear store chain jump table (SAT with model check + UNSAT conflict)
    {
        std::ostringstream ss;
        ss << "(set-option :print-success false)\n"
           << "(set-option :produce-models true)\n"
           << "(set-option :model-check-mode true)\n"
           << "(set-logic QF_ABV)\n"
           << "(declare-const a0 (Array (_ BitVec 16) (_ BitVec 16)))\n"
           << "(declare-const k (_ BitVec 16))\n";
        for (int i = 0; i < 32; ++i) {
            ss << "(define-const a" << (i + 1) << " (Array (_ BitVec 16) (_ BitVec 16)) "
               << "(store a" << i << " (_ bv" << (i * 2) << " 16) (_ bv" << (100 + i) << " 16)))\n";
        }
        ss << "(push 1)\n"
           << "(assert (= (select a32 (_ bv10 16)) (_ bv105 16)))\n"
           << "(assert (= (select a32 (_ bv30 16)) (_ bv115 16)))\n"
           << "(assert (= (select a20 (_ bv10 16)) (_ bv105 16)))\n"
           << "(assert (= (select a32 (_ bv7 16)) (_ bv42 16)))\n"
           << "(assert (= (select a12 (_ bv7 16)) (_ bv42 16)))\n"
           << "(check-sat)\n"
           << "(pop 1)\n"
           << "(push 1)\n"
           << "(assert (= (select a32 (_ bv10 16)) (_ bv999 16)))\n"
           << "(check-sat)\n"
           << "(pop 1)\n"
           << "(push 1)\n"
           << "(assert (= (select a32 (_ bv7 16)) (_ bv1 16)))\n"
           << "(assert (= (select a12 (_ bv7 16)) (_ bv2 16)))\n"
           << "(check-sat)\n"
           << "(pop 1)\n";
        std::string res = run_smt(ss.str());
        chk(res == "sat\nunsat\nunsat\n", ("linear store chain jump got: " + res).c_str());
    }

    // 3. Deferred 1024-bit store payload + 1024-bit nested bvudiv O(w) abstraction lemmas + model check
    {
        std::ostringstream ss;
        ss << "(set-option :print-success false)\n"
           << "(set-option :produce-models true)\n"
           << "(set-option :model-check-mode true)\n"
           << "(set-logic QF_ABV)\n"
           << "(declare-const arr (Array (_ BitVec 1024) (_ BitVec 1024)))\n"
           << "(declare-const x (_ BitVec 1024))\n"
           << "(declare-const y (_ BitVec 1024))\n"
           << "(declare-const z (_ BitVec 1024))\n"
           << "(declare-const idx (_ BitVec 1024))\n";
        for (int i = 0; i < 40; ++i) {
            ss << "(declare-const p" << i << " (_ BitVec 1024))\n"
               << "(declare-const v" << i << " (_ BitVec 1024))\n";
        }
        ss << "(assert (let ((q (bvudiv (bvudiv (bvudiv x y) (bvudiv x z)) (bvudiv y z))))\n"
           << "  (= q (select ";
        for (int i = 39; i >= 0; --i) ss << "(store ";
        ss << "arr";
        for (int i = 0; i < 40; ++i) ss << " p" << i << " v" << i << ")";
        ss << " idx))))\n"
           << "(check-sat)\n";
        std::string res = run_smt(ss.str());
        chk(res == "sat\n", ("1024-bit deferred store + udiv got: " + res).c_str());
    }

    // 4. Exhaustive 4-bit verification of nested ITE (ITE_THEN_ITE/ITE_ELSE_ITE) + EQUAL_ITE + AIG AND merging
    {
        std::string smt = R"(
            (set-option :print-success false)
            (set-option :produce-models true)
            (set-option :model-check-mode true)
            (set-logic QF_BV)
            (declare-const c1 Bool)
            (declare-const c2 Bool)
            (declare-const a (_ BitVec 4))
            (declare-const b (_ BitVec 4))
            (declare-const d (_ BitVec 4))
            (declare-const w1 (_ BitVec 64))
            (declare-const w2 (_ BitVec 64))
            (push 1)
            (assert (or
                (distinct (ite c1 (ite c1 a b) d) (ite c1 a d))
                (distinct (ite c1 (ite c2 a d) d) (ite (and c1 c2) a d))
                (distinct (ite c1 (ite c2 d a) d) (ite (and c1 (not c2)) a d))
                (distinct (ite c1 a (ite c1 b d)) (ite c1 a d))
                (distinct (ite c1 a (ite c2 a d)) (ite (or c1 c2) a d))
                (distinct (ite c1 a (ite c2 d a)) (ite (or c1 (not c2)) a d))
                (distinct (= (ite c1 a b) (ite c1 a d)) (or c1 (= b d)))
                (distinct (= (ite c1 #x0 a) (ite c1 #x1 b)) (and (not c1) (= a b)))))
            (check-sat)
            (pop 1)
            (push 1)
            ; 64-bit equality exercises multi-input positive AND-gate merging in AigCnfEncoder
            (assert (= w1 (bvadd w2 #x0000000000000001)))
            (assert (= (bvsub w1 #x0000000000000001) w2))
            (assert (distinct w1 #x0000000000000000))
            (check-sat)
            (pop 1)
        )";
        std::string res = run_smt(smt);
        chk(res == "unsat\nsat\n", ("nested ITE + merged AND got: " + res).c_str());
    }

    std::cout << "[PASS] test_bv_qfabv_perf_regressions_r2\n";
}

static void test_bv_qfabv_perf_regressions_r3() {
    auto chk = [](bool cond, const char* msg) {
        if (!cond) {
            std::cerr << "FAIL [test_bv_qfabv_perf_regressions_r3]: " << msg << "\n";
            std::abort();
        }
    };
    auto run_smt = [&](const std::string& smt) -> std::string {
        struct CaptureErrLog : LogProxy {
            std::string errs;
            void log(int level, const std::string& msg) override {
                if (level <= LOGLEVEL_ERROR) errs += msg + "\n";
            }
        } log;
        OptionMap opts(log);
        std::ostringstream out;
        HelixSolver solver(opts);
        SMTLIB2Parser parser(solver, opts, out);
        parser.parse_string(smt);
        chk(log.errs.empty(), ("unexpected solver error: " + log.errs).c_str());
        return out.str();
    };

    // 1. Unconditional shadowed-store elimination (even when intermediate index j may alias i)
    //    and array-swap read identity (valid for both i == j and i != j).
    {
        std::string smt = R"(
            (set-option :print-success false)
            (set-option :produce-models true)
            (set-option :model-check-mode true)
            (set-logic QF_ABV)
            (declare-const a (Array (_ BitVec 3) (_ BitVec 4)))
            (declare-const i (_ BitVec 3))
            (declare-const j (_ BitVec 3))
            (declare-const k (_ BitVec 3))
            (declare-const v1 (_ BitVec 4))
            (declare-const v2 (_ BitVec 4))
            (declare-const v3 (_ BitVec 4))
            (push 1)
            (assert (distinct
                (store (store (store a i v1) j v2) i v3)
                (store (store a j v2) i v3)))
            (check-sat)
            (pop 1)
            (push 1)
            (assert (distinct
                (select (store (store a i (select a j)) j (select a i)) i)
                (select a j)))
            (check-sat)
            (pop 1)
            (push 1)
            ; Soundness check: i == j and k != i must NOT wrongly collapse distinct indices
            (assert (= i j))
            (assert (distinct (select (store (store a i v1) j v2) i) v1))
            (check-sat)
            (pop 1)
            (push 1)
            ; ITE-of-store collapse with matching condition
            (declare-const c Bool)
            (assert (distinct
                (ite c (store (ite c (store a i v1) a) j (ite c v2 v3)) a)
                (ite c (store (store a i v1) j v2) a)))
            (check-sat)
            (pop 1)
        )";
        std::string res = run_smt(smt);
        chk(res == "unsat\nunsat\nsat\nunsat\n", ("shadowed/swap/ite-store got: " + res).c_str());
    }

    // 2. Word-level BV order propagation (unsigned & signed min/max) + soundness check
    {
        std::string smt = R"(
            (set-option :print-success false)
            (set-option :produce-models true)
            (set-option :model-check-mode true)
            (set-logic QF_BV)
            (declare-const a (_ BitVec 8))
            (declare-const b (_ BitVec 8))
            (declare-const c (_ BitVec 8))
            (define-fun umin ((x (_ BitVec 8)) (y (_ BitVec 8))) (_ BitVec 8)
                (ite (bvult x y) x y))
            (define-fun umax ((x (_ BitVec 8)) (y (_ BitVec 8))) (_ BitVec 8)
                (ite (bvugt x y) x y))
            (define-fun smin ((x (_ BitVec 8)) (y (_ BitVec 8))) (_ BitVec 8)
                (ite (bvslt x y) x y))
            (define-fun smax ((x (_ BitVec 8)) (y (_ BitVec 8))) (_ BitVec 8)
                (ite (bvsgt x y) x y))
            ; 3-element unsigned sorting network is sorted
            (push 1)
            (assert (let ((a1 (umin a b)) (b1 (umax a b)))
                    (let ((b2 (umin b1 c)) (c2 (umax b1 c)))
                    (let ((a3 (umin a1 b2)) (b3 (umax a1 b2)))
                      (or (bvult b3 a3) (bvult c2 b3))))))
            (check-sat)
            (pop 1)
            ; 3-element signed sorting network is sorted
            (push 1)
            (assert (let ((a1 (smin a b)) (b1 (smax a b)))
                    (let ((b2 (smin b1 c)) (c2 (smax b1 c)))
                    (let ((a3 (smin a1 b2)) (b3 (smax a1 b2)))
                      (or (bvslt b3 a3) (bvslt c2 b3))))))
            (check-sat)
            (pop 1)
            ; Soundness: min(a, b) < max(a, b) is NOT always true (a == b allowed)
            (push 1)
            (assert (not (bvult (umin a b) (umax a b))))
            (check-sat)
            (pop 1)
        )";
        std::string res = run_smt(smt);
        chk(res == "unsat\nunsat\nsat\n", ("bv order prop got: " + res).c_str());
    }

    // 3. Conditional-swap membership cancellation (conjunction, dual disjunction, and partial-set SAT)
    {
        std::string smt = R"(
            (set-option :print-success false)
            (set-option :produce-models true)
            (set-option :model-check-mode true)
            (set-logic QF_BV)
            (declare-const x0 (_ BitVec 8))
            (declare-const x1 (_ BitVec 8))
            (declare-const x2 (_ BitVec 8))
            (declare-const t (_ BitVec 8))
            (declare-const c1 Bool)
            (declare-const c2 Bool)
            (push 1)
            (assert (or (= t x0) (= t x1) (= t x2)))
            (assert (let ((a1 (ite c1 x0 x1)) (b1 (ite c1 x1 x0)))
                    (let ((b2 (ite c2 b1 x2)) (c2v (ite c2 x2 b1)))
                      (and (distinct t a1) (distinct t b2) (distinct t c2v)))))
            (check-sat)
            (pop 1)
            ; Dual disjunction equivalence
            (push 1)
            (assert (let ((a1 (ite c1 x0 x1)) (b1 (ite c1 x1 x0)))
                      (distinct (or (= t a1) (= t b1)) (or (= t x0) (= t x1)))))
            (check-sat)
            (pop 1)
            ; Soundness: missing one output element leaves SAT possible
            (push 1)
            (assert (let ((a1 (ite c1 x0 x1)) (b1 (ite c1 x1 x0)))
                      (and (distinct x0 a1) (distinct x0 x2))))
            (check-sat)
            (pop 1)
        )";
        std::string res = run_smt(smt);
        chk(res == "unsat\nunsat\nsat\n", ("cond swap elim got: " + res).c_str());
    }

    // 4. Array-swap membership + select-over-ITE argmin soundness check
    {
        std::string smt = R"(
            (set-option :print-success false)
            (set-option :produce-models true)
            (set-option :model-check-mode true)
            (set-logic QF_ABV)
            (declare-const arr (Array (_ BitVec 32) (_ BitVec 8)))
            (declare-const base (_ BitVec 32))
            (declare-const q (_ BitVec 32))
            (assert (not (bvult q base)))
            (assert (bvult q (bvadd base (_ bv3 32))))
            (assert (let ((i0 base) (i1 (bvadd base (_ bv1 32))) (i2 (bvadd base (_ bv2 32))))
            (let ((a0 (select arr i0)) (a1 (select arr i1)) (a2 (select arr i2)))
            (let ((c1 (bvult a1 a0)))
            (let ((m1 (ite c1 a1 a0)) (k1 (ite c1 i1 i0)))
            (let ((c2 (bvult a2 m1)))
            (let ((k2 (ite c2 i2 k1)))
            (let ((sw (store (store arr i0 (select arr k2)) k2 a0)))
            (let ((t (select arr q)))
              (and (distinct t (select sw i0))
                   (distinct t (select sw i1))
                   (distinct t (select sw i2))))))))))))
            (check-sat)
        )";
        std::string res = run_smt(smt);
        chk(res == "unsat\n", ("array swap membership got: " + res).c_str());
    }

    std::cout << "[PASS] test_bv_qfabv_perf_regressions_r3\n";
}

static void test_bv_bitwuzla_parity_rewrites() {
    using namespace helix::bv;
    auto chk = [](bool cond, const char* msg) {
        if (!cond) {
            std::cerr << "FAIL test_bv_bitwuzla_parity_rewrites: " << msg << "\n";
            std::abort();
        }
    };
    auto run_smt = [&](const std::string& smt) -> std::string {
        struct CapLog : DefaultLogger {
            std::string errs;
            void log(int level, const std::string& msg) override {
                if (level <= LOGLEVEL_ERROR) errs += msg + "\n";
            }
        } log;
        OptionMap opts(log);
        std::ostringstream out;
        HelixSolver solver(opts);
        SMTLIB2Parser parser(solver, opts, out);
        parser.parse_string(smt);
        chk(log.errs.empty(), ("unexpected solver error: " + log.errs).c_str());
        return out.str();
    };
    DefaultLogger silent;
    silent.set_loglevel(LogProxy::LOGLEVEL_OFF);
#ifdef HELIX_HAS_CADICAL
    constexpr std::string_view kBvBackend = "cadical";
#else
    constexpr std::string_view kBvBackend = "auto";
#endif
    auto mk_app1 = [](Theory& th, const char* op, Term* a) {
        Sort* s1[1] = {a->sort()};
        return th.term(th.get_function(op, s1), a);
    };
    auto mk_app2 = [](Theory& th, const char* op, Term* a, Term* b) {
        Sort* s2[2] = {a->sort(), b->sort()};
        return th.term(th.get_function(op, s2), a, b);
    };
    // Verify rw(lhs) == expected_rhs (optional) and LHS <-> RHS semantically via BvTheory.
    auto check_equiv = [&](Theory& th, BvRewriter& rw, BvTheory& bvt, Term* lhs, const char* label,
                           bool require_changed = false) -> Term* {
        Term* r = rw.rewrite(lhs, {});
        if (require_changed && r == lhs) {
            std::cerr << "FAIL test_bv_bitwuzla_parity_rewrites (not simplified): " << label << "\n";
            std::abort();
        }
        Term* diff = lhs->sort()->is_bool_sort() ? th.mk_not(th.mk_eq(lhs, r))
                                                 : th.mk_not(th.mk_eq(lhs, r));
        if (bvt.solve(std::vector<Term*>{diff}, {}, kBvBackend) != BvResult::UNSAT) {
            std::cerr << "FAIL test_bv_bitwuzla_parity_rewrites (unsound rewrite): " << label << "\n";
            std::abort();
        }
        bvt.reset();
        return r;
    };

    // 1. BVSMOD/BVUDIV/BVUREM by 2^k, including INT_MIN (k = w - 1) guard and k >= w.
    {
        Theory th(Logics::value_of("QF_BV"));
        BvRewriter rw(th);
        BvTheory bvt(th, silent);
        Sort* bv8 = th.get_bitvec_sort(8);
        Term* x = th.term(th.declare_fun("x", {}, bv8));
        Term* r_smod2 = check_equiv(th, rw, bvt, mk_app2(th, smtlib::BVSMOD, x, th.bitvec_const(BigInt(4), 8)),
                                    "bvsmod 2^2", true);
        chk(r_smod2->is_application() && r_smod2->as_app()->function()->name() == smtlib::CONCAT,
            "bvsmod 2^2 -> concat");
        Term* r_smod6 = check_equiv(th, rw, bvt, mk_app2(th, smtlib::BVSMOD, x, th.bitvec_const(BigInt(64), 8)),
                                    "bvsmod 2^6", true);
        chk(r_smod6->is_application() && r_smod6->as_app()->function()->name() == smtlib::CONCAT,
            "bvsmod 2^6 -> concat");
        // k = w - 1 (0x80 == -128 < 0) must NOT rewrite to concat(0, extract(6, 0, x)).
        Term* r_smod7 = check_equiv(th, rw, bvt, mk_app2(th, smtlib::BVSMOD, x, th.bitvec_const(BigInt(128), 8)),
                                    "bvsmod INT_MIN", false);
        chk(!(r_smod7->is_application() && r_smod7->as_app()->function()->name() == smtlib::CONCAT),
            "bvsmod INT_MIN must not become unsigned concat");
        Term* r_udiv = check_equiv(th, rw, bvt, mk_app2(th, smtlib::BVUDIV, x, th.bitvec_const(BigInt(8), 8)),
                                   "bvudiv 2^3", true);
        chk(r_udiv->is_application() && r_udiv->as_app()->function()->name() == smtlib::CONCAT,
            "bvudiv 2^3 -> concat");
        Term* r_urem = check_equiv(th, rw, bvt, mk_app2(th, smtlib::BVUREM, x, th.bitvec_const(BigInt(8), 8)),
                                   "bvurem 2^3", true);
        chk(r_urem->is_application() && r_urem->as_app()->function()->name() == smtlib::CONCAT,
            "bvurem 2^3 -> concat");
        // k >= w edge cases (using constant > 2^(w-1) is fine for bvudiv/bvurem; exact 2^w doesn't fit in w bits).
        check_equiv(th, rw, bvt, mk_app2(th, smtlib::BVUDIV, x, th.bitvec_const(BigInt(128), 8)),
                    "bvudiv 2^7", true);
        check_equiv(th, rw, bvt, mk_app2(th, smtlib::BVUREM, x, th.bitvec_const(BigInt(128), 8)),
                    "bvurem 2^7", true);
    }

    // 2. DISTINCT_CARD, BV_XOR_NOT, ITE_THEN/ELSE_ITE with not/bvnot, ITE_COND_EQUAL / ITE_BOOL_TO_BV1.
    {
        Theory th(Logics::value_of("QF_BV"));
        BvRewriter rw(th);
        BvTheory bvt(th, silent);
        Sort* bool_s = th.bool_sort();
        Sort* bv1 = th.get_bitvec_sort(1);
        Sort* bv4 = th.get_bitvec_sort(4);
        Sort* bv8 = th.get_bitvec_sort(8);
        Term* c = th.term(th.declare_fun("c", {}, bool_s));
        Term* c1 = th.term(th.declare_fun("c1", {}, bool_s));
        Term* p = th.term(th.declare_fun("p", {}, bool_s));
        Term* q = th.term(th.declare_fun("q", {}, bool_s));
        Term* b1 = th.term(th.declare_fun("b1", {}, bv1));
        Term* x = th.term(th.declare_fun("x", {}, bv8));
        Term* y = th.term(th.declare_fun("y", {}, bv8));
        Term* z = th.term(th.declare_fun("z", {}, bv8));
        Term* h1 = th.term(th.declare_fun("h1", {}, bv4));
        Term* h2 = th.term(th.declare_fun("h2", {}, bv4));
        Term* l1 = th.term(th.declare_fun("l1", {}, bv4));
        Term* l2 = th.term(th.declare_fun("l2", {}, bv4));

        // DISTINCT_CARD
        Sort* sb3[3] = {bool_s, bool_s, bool_s};
        chk(rw.rewrite(th.term(th.get_function(smtlib::DISTINCT, sb3), std::array<Term*, 3>{c, c1, p}), {}) ==
                th.false_term(),
            "distinct bool arity 3 -> false");
        Sort* bv2 = th.get_bitvec_sort(2);
        Sort* s2_5[5] = {bv2, bv2, bv2, bv2, bv2};
        std::vector<Term*> d5;
        for (int i = 0; i < 5; ++i) d5.push_back(th.term(th.declare_fun("d" + std::to_string(i), {}, bv2)));
        chk(rw.rewrite(th.term(th.get_function(smtlib::DISTINCT, s2_5), d5), {}) == th.false_term(),
            "distinct bv2 arity 5 -> false");
        Sort* s2_4[4] = {bv2, bv2, bv2, bv2};
        std::vector<Term*> d4(d5.begin(), d5.begin() + 4);
        chk(bvt.solve(std::vector<Term*>{rw.rewrite(th.term(th.get_function(smtlib::DISTINCT, s2_4), d4), {})},
                      {}, kBvBackend) == BvResult::SAT,
            "distinct bv2 arity 4 is SAT");
        bvt.reset();

        // BV_XOR_NOT: (bvxor (bvnot x) (bvnot y)) -> (bvxor x y)
        Term* rxn = check_equiv(th, rw, bvt,
            mk_app2(th, smtlib::BVXOR, mk_app1(th, smtlib::BVNOT, x), mk_app1(th, smtlib::BVNOT, y)),
            "bvxor bvnot bvnot", true);
        chk(rxn->is_application() && rxn->as_app()->function()->name() == smtlib::BVXOR, "xor not stripped");

        // ITE_THEN_ITE / ITE_ELSE_ITE with not / bvnot wrappers
        check_equiv(th, rw, bvt,
            th.mk_ite(c, th.mk_not(th.mk_ite(c1, p, th.mk_not(q))), q),
            "ite_then_ite bool not", true);
        check_equiv(th, rw, bvt,
            th.mk_ite(c, th.mk_not(th.mk_ite(c, p, q)), p),
            "ite_then_ite bool same cond", true);
        check_equiv(th, rw, bvt,
            th.mk_ite(c, x, mk_app1(th, smtlib::BVNOT, th.mk_ite(c1, mk_app1(th, smtlib::BVNOT, x), y))),
            "ite_else_ite bvnot", true);
        check_equiv(th, rw, bvt,
            th.mk_ite(c, mk_app1(th, smtlib::BVNOT, th.mk_ite(c1, y, mk_app1(th, smtlib::BVNOT, x))), x),
            "ite_then_ite bvnot", true);

        // ITE_COND_EQUAL / ITE_BOOL_TO_BV1 (Bool + 1-bit BV, both constants & both polarities)
        chk(check_equiv(th, rw, bvt, th.mk_ite(th.mk_eq(p, th.true_term()), th.true_term(), th.false_term()),
                        "ite cond eq bool true", true) == p,
            "ite (= p true) true false -> p");
        chk(check_equiv(th, rw, bvt, th.mk_ite(th.mk_eq(p, th.false_term()), th.true_term(), th.false_term()),
                        "ite cond eq bool false inv", true) == th.mk_not(p),
            "ite (= p false) true false -> not p");
        chk(check_equiv(th, rw, bvt,
                        th.mk_ite(th.mk_eq(b1, th.bitvec_const(BigInt(1), 1)),
                                  th.bitvec_const(BigInt(1), 1), th.bitvec_const(BigInt(0), 1)),
                        "ite bool_to_bv1 pos", true) == b1,
            "ite (= b1 1) 1 0 -> b1");
        chk(check_equiv(th, rw, bvt,
                        th.mk_ite(th.mk_eq(b1, th.bitvec_const(BigInt(0), 1)),
                                  th.bitvec_const(BigInt(0), 1), th.bitvec_const(BigInt(1), 1)),
                        "ite bool_to_bv1 zero pos", true) == b1,
            "ite (= b1 0) 0 1 -> b1");
        check_equiv(th, rw, bvt,
                    th.mk_ite(th.mk_eq(b1, th.bitvec_const(BigInt(1), 1)),
                              th.bitvec_const(BigInt(0), 1), th.bitvec_const(BigInt(1), 1)),
                    "ite bool_to_bv1 neg", true);

        // ITE_BV_CONCAT (with bvnot wrapper)
        Term* r_icat = check_equiv(th, rw, bvt,
            th.mk_ite(c, mk_app2(th, smtlib::CONCAT, h1, l1),
                      mk_app1(th, smtlib::BVNOT, mk_app2(th, smtlib::CONCAT, mk_app1(th, smtlib::BVNOT, h1), l2))),
            "ite_bv_concat bvnot", true);
        chk(r_icat->is_application() && r_icat->as_app()->function()->name() == smtlib::CONCAT,
            "ite_bv_concat -> concat");

        // ITE_BV_OP (comm + non-comm)
        check_equiv(th, rw, bvt,
            th.mk_ite(c, mk_app2(th, smtlib::BVADD, x, y), mk_app2(th, smtlib::BVADD, z, x)),
            "ite_bv_op bvadd comm", true);
        check_equiv(th, rw, bvt,
            th.mk_ite(c, mk_app2(th, smtlib::BVAND, x, y), mk_app2(th, smtlib::BVAND, x, z)),
            "ite_bv_op bvand", true);
        check_equiv(th, rw, bvt,
            th.mk_ite(c, mk_app2(th, smtlib::BVMUL, x, y), mk_app2(th, smtlib::BVMUL, z, x)),
            "ite_bv_op bvmul comm", true);
        check_equiv(th, rw, bvt,
            th.mk_ite(c, mk_app2(th, smtlib::BVUDIV, x, y), mk_app2(th, smtlib::BVUDIV, x, z)),
            "ite_bv_op bvudiv left", true);
        // Non-commutative bvudiv must NOT swap operands
        Term* udiv_nc = th.mk_ite(c, mk_app2(th, smtlib::BVUDIV, x, y), mk_app2(th, smtlib::BVUDIV, y, z));
        chk(check_equiv(th, rw, bvt, udiv_nc, "ite_bv_op bvudiv non-comm", false) == udiv_nc,
            "ite_bv_op bvudiv must not swap");
        check_equiv(th, rw, bvt,
            th.mk_ite(c, mk_app2(th, smtlib::BVUREM, x, y), mk_app2(th, smtlib::BVUREM, z, y)),
            "ite_bv_op bvurem right", true);
        (void)h2;
    }

    // 3. EQUAL_CONST mixed runs, EQUAL_ITE_INVERTED, EQUAL_BV_UDIV1, EQUAL_BV_MUL_UDIV_ZERO.
    {
        Theory th(Logics::value_of("QF_BV"));
        BvRewriter rw(th);
        BvTheory bvt(th, silent);
        Sort* bool_s = th.bool_sort();
        Sort* bv8 = th.get_bitvec_sort(8);
        Term* c = th.term(th.declare_fun("c", {}, bool_s));
        Term* p = th.term(th.declare_fun("p", {}, bool_s));
        Term* q = th.term(th.declare_fun("q", {}, bool_s));
        Term* a = th.term(th.declare_fun("a", {}, bv8));
        Term* b = th.term(th.declare_fun("b", {}, bv8));

        Term* r_and_c = check_equiv(th, rw, bvt,
            th.mk_eq(mk_app2(th, smtlib::BVAND, a, b), th.bitvec_const(BigInt(0x3c), 8)),
            "equal_const bvand 0x3c", true);
        chk(r_and_c->is_application() && r_and_c->as_app()->function()->name() == smtlib::AND,
            "bvand mixed const splits into AND");
        Term* r_or_c = check_equiv(th, rw, bvt,
            th.mk_eq(mk_app2(th, smtlib::BVOR, a, b), th.bitvec_const(BigInt(0x0f), 8)),
            "equal_const bvor 0x0f", true);
        chk(r_or_c->is_application() && r_or_c->as_app()->function()->name() == smtlib::AND,
            "bvor mixed const splits into AND");

        check_equiv(th, rw, bvt, th.mk_eq(p, th.mk_not(th.mk_ite(c, p, q))),
                    "equal_ite_inverted bool", true);
        check_equiv(th, rw, bvt, th.mk_eq(a, mk_app1(th, smtlib::BVNOT, th.mk_ite(c, b, a))),
                    "equal_ite_inverted bv", true);

        chk(check_equiv(th, rw, bvt,
                        th.mk_eq(th.bitvec_const(BigInt(0), 8),
                                 mk_app2(th, smtlib::BVUDIV, th.bitvec_const(BigInt(0xff), 8), a)),
                        "equal_bv_udiv1", true) == th.false_term(),
            "(= 0 (bvudiv ~0 a)) -> false");
        check_equiv(th, rw, bvt,
                    th.mk_eq(mk_app2(th, smtlib::BVMUL, mk_app2(th, smtlib::BVUDIV, a, b), b),
                             th.bitvec_const(BigInt(0), 8)),
                    "equal_bv_mul_udiv_zero", true);
        // Spot-check boundary values for bvmul(bvudiv(a, b), b) == 0 via SMT model check.
        std::string smt_z = R"(
            (set-option :print-success false)
            (set-option :produce-models true)
            (set-option :model-check-mode true)
            (set-logic QF_BV)
            (declare-const a (_ BitVec 8))
            (declare-const b (_ BitVec 8))
            (push 1)
            (assert (= (bvmul (bvudiv a b) b) #x00))
            (assert (not (or (= b #x00) (bvugt b a))))
            (check-sat)
            (pop 1)
            (push 1)
            (assert (= (bvmul (bvudiv a b) b) #x00))
            (assert (= b #x00))
            (check-sat)
            (pop 1)
        )";
        chk(run_smt(smt_z) == "unsat\nsat\n", "equal_bv_mul_udiv_zero smt check");
    }

    // 4. BV_ADD_ITE1/2, BV_ADD_SHL, BV_MUL_BV1/ITE/CONST_ADD, BV_AND_XOR/XNOR,
    //    BV_SHR_NOT, NORM_BV_CONCAT_BV_NOT, BV_CONCAT_AND, BV_SLT_BV_UDIV1, BV_ULT_ITE/BV_SLT_ITE.
    {
        Theory th(Logics::value_of("QF_BV"));
        BvRewriter rw(th);
        BvTheory bvt(th, silent);
        Sort* bool_s = th.bool_sort();
        Sort* bv1 = th.get_bitvec_sort(1);
        Sort* bv4 = th.get_bitvec_sort(4);
        Sort* bv8 = th.get_bitvec_sort(8);
        Term* c = th.term(th.declare_fun("c", {}, bool_s));
        Term* x = th.term(th.declare_fun("x", {}, bv8));
        Term* y = th.term(th.declare_fun("y", {}, bv8));
        Term* z = th.term(th.declare_fun("z", {}, bv8));
        Term* b1a = th.term(th.declare_fun("b1a", {}, bv1));
        Term* b1b = th.term(th.declare_fun("b1b", {}, bv1));
        Term* h = th.term(th.declare_fun("h", {}, bv4));
        Term* l = th.term(th.declare_fun("l", {}, bv4));
        Term* zero8 = th.bitvec_const(BigInt(0), 8);

        // BV_ADD_SHL is lowered at bitblast time to preserve ring algebra during rewriting.
        Term* add_shl = mk_app2(th, smtlib::BVADD, x, mk_app2(th, smtlib::BVSHL, y, x));
        Term* or_shl = mk_app2(th, smtlib::BVOR, x, mk_app2(th, smtlib::BVSHL, y, x));
        chk(rw.rewrite(add_shl, {}) == add_shl, "bv_add_shl preserves bvadd during rewriting");
        chk(bvt.solve(std::vector<Term*>{th.mk_not(th.mk_eq(add_shl, or_shl))}, {}, kBvBackend) == BvResult::UNSAT,
            "bv_add_shl bitblast lowering is sound");
        bvt.reset();
        check_equiv(th, rw, bvt,
            mk_app2(th, smtlib::BVADD,
                    mk_app1(th, smtlib::BVNOT, th.mk_ite(c, x, y)),
                    mk_app1(th, smtlib::BVNOT, th.mk_ite(c, x, z))),
            "bv_add_ite1 bvnot", true);
        check_equiv(th, rw, bvt,
            mk_app2(th, smtlib::BVADD, x, th.mk_ite(c, zero8, y)),
            "bv_add_ite2 general", true);

        Term* r_mul1 = check_equiv(th, rw, bvt, mk_app2(th, smtlib::BVMUL, b1a, b1b), "bv_mul_bv1", true);
        chk(r_mul1->is_application() && r_mul1->as_app()->function()->name() == smtlib::BVAND,
            "1-bit bvmul -> bvand");
        check_equiv(th, rw, bvt, mk_app2(th, smtlib::BVMUL, x, th.mk_ite(c, zero8, y)), "bv_mul_ite", true);
        check_equiv(th, rw, bvt,
            mk_app2(th, smtlib::BVMUL, th.bitvec_const(BigInt(3), 8),
                    mk_app2(th, smtlib::BVADD, x, th.bitvec_const(BigInt(5), 8))),
            "bv_mul_const_add", true);

        check_equiv(th, rw, bvt, mk_app2(th, smtlib::BVAND, x, mk_app2(th, smtlib::BVXOR, x, y)),
                    "bv_and_xor", true);
        check_equiv(th, rw, bvt,
                    mk_app2(th, smtlib::BVAND, x, mk_app1(th, smtlib::BVNOT, mk_app2(th, smtlib::BVXOR, x, y))),
                    "bv_and_xnor", true);
        check_equiv(th, rw, bvt,
                    mk_app2(th, smtlib::BVAND, mk_app1(th, smtlib::BVNOT, x), mk_app2(th, smtlib::BVXOR, x, y)),
                    "bv_and_not_xor", true);

        check_equiv(th, rw, bvt,
                    mk_app2(th, smtlib::BVLSHR, mk_app1(th, smtlib::BVNOT, x), x),
                    "bv_shr_not", true);

        Term* r_cat_not = check_equiv(th, rw, bvt,
            mk_app2(th, smtlib::CONCAT, mk_app1(th, smtlib::BVNOT, h), mk_app1(th, smtlib::BVNOT, l)),
            "norm_bv_concat_bv_not", true);
        chk(r_cat_not->is_application() && r_cat_not->as_app()->function()->name() == smtlib::BVNOT,
            "concat(bvnot, bvnot) -> bvnot(concat)");

        check_equiv(th, rw, bvt,
            mk_app2(th, smtlib::CONCAT,
                    mk_app1(th, smtlib::BVNOT, mk_app2(th, smtlib::BVAND, h, th.bitvec_const(BigInt(0x5), 4))),
                    l),
            "bv_concat_and bvnot", true);

        Term* r_slt_div = check_equiv(th, rw, bvt,
            mk_app2(th, smtlib::BVSLT, zero8,
                    mk_app2(th, smtlib::BVUDIV, th.bitvec_const(BigInt(0x7f), 8), x)),
            "bv_slt_bv_udiv1 pos", true);
        chk(r_slt_div->is_application() && r_slt_div->as_app()->function()->name() == smtlib::AND,
            "bvslt 0 (bvudiv pos x) -> and");
        // msb(c) == 1 must NOT apply BV_SLT_BV_UDIV1.
        Term* slt_neg_c = mk_app2(th, smtlib::BVSLT, zero8,
                                  mk_app2(th, smtlib::BVUDIV, th.bitvec_const(BigInt(0x80), 8), x));
        chk(check_equiv(th, rw, bvt, slt_neg_c, "bv_slt_bv_udiv1 neg c", false) == slt_neg_c,
            "bvslt 0 (bvudiv neg x) untouched");
        // w = 1 boundary case: (bvslt #b0 (bvudiv #b0 b1a)) is always false.
        chk(check_equiv(th, rw, bvt,
                        mk_app2(th, smtlib::BVSLT, th.bitvec_const(BigInt(0), 1),
                                mk_app2(th, smtlib::BVUDIV, th.bitvec_const(BigInt(0), 1), b1a)),
                        "bv_slt_bv_udiv1 w=1", true) == th.false_term(),
            "bvslt 0 (bvudiv 0 b1) -> false");

        check_equiv(th, rw, bvt,
            mk_app2(th, smtlib::BVULT, th.mk_ite(c, x, y), th.mk_ite(c, x, z)),
            "bv_ult_ite", true);
        check_equiv(th, rw, bvt,
                    mk_app2(th, smtlib::BVSGE,
                            mk_app1(th, smtlib::BVNOT, th.mk_ite(c, y, x)),
                            mk_app1(th, smtlib::BVNOT, th.mk_ite(c, z, x))),
                    "bv_slt_ite bvnot", true);
    }

    // 5. BvNormalize::normalize_bv_eq const-mul-over-add AIG tie-break.
    {
        Theory th(Logics::value_of("QF_BV"));
        BvTheory bvt(th, silent);
        Sort* bv8 = th.get_bitvec_sort(8);
        std::vector<Term*> vs;
        for (int i = 0; i < 6; ++i) vs.push_back(th.term(th.declare_fun("n" + std::to_string(i), {}, bv8)));
        Term* lhs = mk_app2(th, smtlib::BVADD,
                            mk_app2(th, smtlib::BVMUL, th.bitvec_const(BigInt(3), 8),
                                    mk_app2(th, smtlib::BVADD, vs[0], vs[1])),
                            vs[2]);
        Term* rhs = mk_app2(th, smtlib::BVADD,
                            mk_app2(th, smtlib::BVADD, vs[3], vs[4]),
                            mk_app2(th, smtlib::BVADD, vs[5], th.bitvec_const(BigInt(1), 8)));
        Term* eq = th.mk_eq(lhs, rhs);
        Term* norm = BvNormalize::normalize_bv_eq(th, eq);
        chk(bvt.solve(std::vector<Term*>{th.mk_not(th.mk_eq(eq, norm))}, {}, kBvBackend) == BvResult::UNSAT,
            "normalize_bv_eq sound");
        bvt.reset();
    }

    // 6. BvPreproc::apply_embedded_constraints recurses into BV ops without self-cycles.
    {
        Theory th(Logics::value_of("QF_BV"));
        BvTheory bvt(th, silent);
        Sort* bv8 = th.get_bitvec_sort(8);
        Term* x = th.term(th.declare_fun("x", {}, bv8));
        Term* y = th.term(th.declare_fun("y", {}, bv8));
        Term* cond = mk_app2(th, smtlib::BVULT, x, y);
        Term* a1 = th.mk_eq(mk_app2(th, smtlib::BVADD, x,
                                    th.mk_ite(cond, th.bitvec_const(BigInt(1), 8), th.bitvec_const(BigInt(2), 8))),
                            th.bitvec_const(BigInt(5), 8));
        std::vector<Term*> as{cond, a1};
        std::vector<bool> skip(as.size(), false);
        bool ch = BvPreproc::apply_embedded_constraints(th, as, skip);
        chk(ch && as[0] == cond && as[1] != a1, "embedded_constraints recurses into bvadd/ite without self-cycle");
        // Verify original and simplified assertions are equisatisfiable (x + 1 == 5 && x < y).
        chk(bvt.solve(as, {}, kBvBackend) == BvResult::SAT, "embedded_constraints result SAT");
        bvt.reset();
    }

    // 7. BvPreproc::apply_skeleton_preproc runs under default "auto" backend when CaDiCaL is present.
#ifdef HELIX_HAS_CADICAL
    {
        Theory th(Logics::value_of("QF_BV"));
        Sort* bool_s = th.bool_sort();
        Sort* bv8 = th.get_bitvec_sort(8);
        Term* p = th.term(th.declare_fun("p", {}, bool_s));
        Term* q = th.term(th.declare_fun("q", {}, bool_s));
        Term* x = th.term(th.declare_fun("x", {}, bv8));
        // Skeleton forces p = true and q = true via (or p q) and (not q) -> Wait: make p forced!
        // (and (or p q) (or p (not q))) forces p = true.
        std::vector<Term*> as{
            th.mk_or(p, q),
            th.mk_or(p, th.mk_not(q)),
            th.mk_eq(x, th.mk_ite(p, th.bitvec_const(BigInt(7), 8), th.bitvec_const(BigInt(9), 8))),
        };
        std::vector<bool> skip(as.size(), false);
        size_t before = as.size();
        bool unsat = BvPreproc::apply_skeleton_preproc(th, as, skip, "auto");
        chk(!unsat && as.size() > before, "skeleton_preproc runs under auto backend and extracts backbone");
    }
#endif

    // 8. AigCnfEncoder 6-clause propagation-complete match_ite and parent_count > 1 guard.
    {
        Theory th(Logics::value_of("QF_BV"));
        auto sat1 = make_sat_solver(kBvBackend, th, silent);
        AigMgr mgr1;
        AigLit c = mgr1.mk_var(), t = mgr1.mk_var(), e = mgr1.mk_var();
        AigLit ite = mgr1.mk_ite(c, t, e);
        AigCnfEncoder enc1(mgr1, *sat1);
        enc1.encode(ite);
        chk(enc1.stats().num_ites == 1 && enc1.stats().num_clauses == 6 && enc1.stats().num_lits == 18,
            "match_ite uses 6-clause propagation-complete Tseitin encoding");

        auto sat2 = make_sat_solver(kBvBackend, th, silent);
        AigMgr mgr2;
        AigLit c2 = mgr2.mk_var(), t2 = mgr2.mk_var(), e2 = mgr2.mk_var(), x2 = mgr2.mk_var();
        AigLit ite2 = mgr2.mk_ite(c2, t2, e2);
        // Share one inner AND node (~(c2 & ~t2)) so parent_count > 1 disables match_ite extraction.
        AigLit shared = mgr2.mk_and(c2, mgr2.mk_not(t2));
        AigLit other = mgr2.mk_and(shared, x2);
        AigCnfEncoder enc2(mgr2, *sat2);
        enc2.encode(ite2);
        enc2.encode(other);
        chk(mgr2.parent_count(shared) > 1 && enc2.stats().num_ites == 0,
            "match_ite skips shared inner AND (parent_count > 1)");
    }

    // 9. Lazy abstraction refinement emits at most 1 violated lemma per term per round.
    {
        AigMgr aig;
        BitBlaster bb(aig);
        uint32_t w = 8;
        auto mk_bv = [&]() {
            Bits v;
            for (uint32_t i = 0; i < w; ++i) v.push_back(aig.mk_var());
            return v;
        };
        Bits x = mk_bv(), s = mk_bv(), t = mk_bv();
        // Pick values violating multiple MUL/UDIV/UREM lemmas at once.
        size_t mul_cnt = 0;
        uint64_t mul_mask = 0;
        chk(emit_violated_mul_lemmas(aig, bb, w, x, s, t, BigInt(0), BigInt(0), BigInt(1), mul_mask,
                                     [&](const std::vector<AigLit>&) { ++mul_cnt; return true; }),
            "mul lemma emitted");
        chk(mul_cnt == 1, "emit_violated_mul_lemmas emits at most 1 lemma per round");

        size_t udiv_cnt = 0;
        uint64_t udiv_mask = 0;
        chk(emit_violated_udiv_lemmas(aig, bb, w, x, s, t, BigInt(5), BigInt(255), BigInt(7), udiv_mask,
                                      [&](const std::vector<AigLit>&) { ++udiv_cnt; return true; }),
            "udiv lemma emitted");
        chk(udiv_cnt == 1, "emit_violated_udiv_lemmas emits at most 1 lemma per round");
        uint64_t prev_udiv_mask = udiv_mask;
        size_t udiv_rounds = 1;
        while (udiv_rounds < 64) {
            udiv_cnt = 0;
            bool more = emit_violated_udiv_lemmas(aig, bb, w, x, s, t, BigInt(5), BigInt(255), BigInt(7), udiv_mask,
                                                  [&](const std::vector<AigLit>&) { ++udiv_cnt; return true; });
            if (!more) {
                chk(udiv_cnt == 0, "emit_violated_udiv_lemmas deduplicates via mask");
                break;
            }
            chk(udiv_cnt == 1 && (udiv_mask & ~prev_udiv_mask) != 0,
                "emit_violated_udiv_lemmas advances mask by a fresh single lemma");
            prev_udiv_mask = udiv_mask;
            ++udiv_rounds;
        }
        chk(udiv_rounds < 64, "emit_violated_udiv_lemmas terminates");

        size_t urem_cnt = 0;
        uint64_t urem_mask = 0;
        chk(emit_violated_urem_lemmas(aig, bb, w, x, s, t, BigInt(3), BigInt(2), BigInt(5), urem_mask,
                                      [&](const std::vector<AigLit>&) { ++urem_cnt; return true; }),
            "urem lemma emitted");
        chk(urem_cnt == 1, "emit_violated_urem_lemmas emits at most 1 lemma per round");
    }

    std::cout << "[PASS] test_bv_bitwuzla_parity_rewrites\n";
}

static void test_bv_global_adder_and_shift_rewrites() {
    using namespace helix::bv;
    auto chk = [](bool cond, const char* msg) {
        if (!cond) {
            std::cerr << "FAIL test_bv_global_adder_and_shift_rewrites: " << msg << "\n";
            std::abort();
        }
    };
    DefaultLogger silent;
    silent.set_loglevel(LogProxy::LOGLEVEL_OFF);
#ifdef HELIX_HAS_CADICAL
    constexpr std::string_view kBvBackend = "cadical";
#else
    constexpr std::string_view kBvBackend = "auto";
#endif
    auto mk1 = [](Theory& th, const char* op, Term* a) {
        Sort* s1[1] = {a->sort()};
        return th.term(th.get_function(op, s1), a);
    };
    auto mk2 = [](Theory& th, const char* op, Term* a, Term* b) {
        Sort* s2[2] = {a->sort(), b->sort()};
        return th.term(th.get_function(op, s2), a, b);
    };
    auto check_equiv = [&](Theory& th, BvRewriter& rw, BvTheory& bvt, Term* lhs, const char* label,
                           bool require_changed = true) -> Term* {
        Term* r = rw.rewrite(lhs, {});
        if (require_changed && r == lhs) {
            std::cerr << "FAIL test_bv_global_adder_and_shift_rewrites (not simplified): " << label << "\n";
            std::abort();
        }
        Term* diff = th.mk_not(th.mk_eq(lhs, r));
        if (bvt.solve(std::vector<Term*>{diff}, {}, kBvBackend) != BvResult::UNSAT) {
            std::cerr << "FAIL test_bv_global_adder_and_shift_rewrites (unsound): " << label << "\n";
            std::abort();
        }
        bvt.reset();
        return r;
    };

    // 1. Global adder-chain common-prefix normalization (positive + negated shared sub-sums)
    {
        Theory th(Logics::value_of("QF_BV"));
        BvRewriter rw(th);
        BvTheory bvt(th, silent);
        Sort* bv16 = th.get_bitvec_sort(16);
        std::vector<Term*> xs;
        for (int i = 0; i < 6; ++i) xs.push_back(th.term(th.declare_fun("x" + std::to_string(i), {}, bv16)));
        Term* y = th.term(th.declare_fun("y", {}, bv16));
        Term* z = th.term(th.declare_fun("z", {}, bv16));
        // Build positive chain in scrambled order vs negated chains sharing x0..x3.
        Term* pos = mk2(th, smtlib::BVADD, xs[4],
                        mk2(th, smtlib::BVADD, xs[0],
                            mk2(th, smtlib::BVADD, xs[5],
                                mk2(th, smtlib::BVADD, xs[1],
                                    mk2(th, smtlib::BVADD, xs[2], xs[3])))));
        Term* neg_part1 = mk2(th, smtlib::BVADD, mk1(th, smtlib::BVNEG, xs[3]),
                              mk2(th, smtlib::BVADD, mk1(th, smtlib::BVNEG, xs[1]),
                                  mk2(th, smtlib::BVADD, mk1(th, smtlib::BVNEG, xs[2]),
                                      mk2(th, smtlib::BVADD, mk1(th, smtlib::BVNEG, xs[0]), y))));
        Term* neg_part2 = mk2(th, smtlib::BVADD, mk1(th, smtlib::BVNEG, xs[2]),
                              mk2(th, smtlib::BVADD, mk1(th, smtlib::BVNEG, xs[3]),
                                  mk2(th, smtlib::BVADD, mk1(th, smtlib::BVNEG, xs[0]),
                                      mk2(th, smtlib::BVADD, mk1(th, smtlib::BVNEG, xs[1]),
                                          mk2(th, smtlib::BVADD, mk1(th, smtlib::BVNEG, xs[4]), z)))));
        std::vector<Term*> orig{
            mk2(th, smtlib::BVULE, pos, th.bitvec_const(BigInt(1000), 16)),
            mk2(th, smtlib::BVUGE, neg_part1, th.bitvec_const(BigInt(2), 16)),
            mk2(th, smtlib::BVULE, neg_part2, th.bitvec_const(BigInt(50), 16)),
        };
        std::vector<Term*> norm = orig;
        std::vector<bool> skip(norm.size(), false);
        bool ch = BvNormalize::normalize_assertions(th, rw, norm, skip);
        chk(ch, "global adder-chain normalization shrinks shared +/- chains");
        // Verify semantic equivalence of each normalized assertion.
        for (size_t i = 0; i < orig.size(); ++i) {
            chk(bvt.solve(std::vector<Term*>{th.mk_not(th.mk_eq(orig[i], norm[i]))}, {}, kBvBackend) ==
                    BvResult::UNSAT,
                "normalized assertion equivalent to original");
            bvt.reset();
        }
    }

    // 2. BV_AND_CONCAT (all 3 direct cases + all 3 De Morgan bvnot(concat) duals)
    {
        Theory th(Logics::value_of("QF_BV"));
        BvRewriter rw(th);
        BvTheory bvt(th, silent);
        Sort* bv4 = th.get_bitvec_sort(4);
        Term* a = th.term(th.declare_fun("a", {}, bv4));
        Term* b = th.term(th.declare_fun("b", {}, bv4));
        Term* z4 = th.bitvec_const(BigInt(0), 4);
        Term* o4 = th.bitvec_const(BigInt(0xf), 4);
        Term* c_za = mk2(th, smtlib::CONCAT, z4, a);
        Term* c_bz = mk2(th, smtlib::CONCAT, b, z4);
        Term* c_bo = mk2(th, smtlib::CONCAT, b, o4);
        Term* c_oa = mk2(th, smtlib::CONCAT, o4, a);
        chk(check_equiv(th, rw, bvt, mk2(th, smtlib::BVAND, c_za, c_bz), "and_concat z/z") ==
                th.bitvec_const(BigInt(0), 8),
            "and_concat (0,a)&(b,0) -> 0");
        chk(check_equiv(th, rw, bvt, mk2(th, smtlib::BVAND, c_za, c_bo), "and_concat z/o") == c_za,
            "and_concat (0,a)&(b,~0) -> (0,a)");
        Term* r_oo = check_equiv(th, rw, bvt, mk2(th, smtlib::BVAND, c_oa, c_bo), "and_concat o/o");
        chk(r_oo->is_application() && r_oo->as_app()->function()->name() == smtlib::CONCAT,
            "and_concat (~0,a)&(b,~0) -> (b,a)");
        // De Morgan duals
        chk(check_equiv(th, rw, bvt,
                        mk2(th, smtlib::BVAND, mk1(th, smtlib::BVNOT, c_oa), mk1(th, smtlib::BVNOT, c_bo)),
                        "and_concat neg o/o") == th.bitvec_const(BigInt(0), 8),
            "and_concat ~(~0,a)&~(b,~0) -> 0");
        check_equiv(th, rw, bvt,
                    mk2(th, smtlib::BVAND, mk1(th, smtlib::BVNOT, c_oa), mk1(th, smtlib::BVNOT, c_bz)),
                    "and_concat neg o/z");
        Term* r_nzz = check_equiv(th, rw, bvt,
                                  mk2(th, smtlib::BVAND, mk1(th, smtlib::BVNOT, c_za), mk1(th, smtlib::BVNOT, c_bz)),
                                  "and_concat neg z/z");
        chk(r_nzz->is_application() && r_nzz->as_app()->function()->name() == smtlib::BVNOT,
            "and_concat ~(0,a)&~(b,0) -> ~(b,a)");
    }

    // 3. BVASHR constant lowering, shift by constant-branch ITE, BV_MUL_CONST_SHL, NORM_BV_SHL_NEG
    {
        Theory th(Logics::value_of("QF_BV"));
        BvRewriter rw(th);
        BvTheory bvt(th, silent);
        Sort* bool_s = th.bool_sort();
        Sort* bv1 = th.get_bitvec_sort(1);
        Sort* bv8 = th.get_bitvec_sort(8);
        Term* c = th.term(th.declare_fun("c", {}, bool_s));
        Term* b1 = th.term(th.declare_fun("b1", {}, bv1));
        Term* x = th.term(th.declare_fun("x", {}, bv8));
        Term* y = th.term(th.declare_fun("y", {}, bv8));

        Term* r_ashr1 = check_equiv(th, rw, bvt, mk2(th, smtlib::BVASHR, x, th.bitvec_const(BigInt(1), 8)),
                                    "bvashr k=1");
        chk(r_ashr1->is_application() && r_ashr1->as_app()->function()->name() == smtlib::CONCAT,
            "bvashr k=1 -> concat");
        Term* r_ashr3 = check_equiv(th, rw, bvt, mk2(th, smtlib::BVASHR, x, th.bitvec_const(BigInt(3), 8)),
                                    "bvashr k=3");
        chk(r_ashr3->is_application() && r_ashr3->as_app()->function()->name() == smtlib::CONCAT,
            "bvashr k=3 -> concat");
        Term* r_ashr9 = check_equiv(th, rw, bvt, mk2(th, smtlib::BVASHR, x, th.bitvec_const(BigInt(9), 8)),
                                    "bvashr k>=w");
        chk(r_ashr9->is_application() && r_ashr9->as_app()->function()->name() == smtlib::REPEAT,
            "bvashr k>=w -> repeat");
        chk(check_equiv(th, rw, bvt, mk2(th, smtlib::BVASHR, b1, th.bitvec_const(BigInt(1), 1)),
                        "bvashr w=1 k=1", false) == b1,
            "bvashr w=1 k=1 -> self");

        Term* sh_ite = th.mk_ite(c, th.bitvec_const(BigInt(2), 8), th.bitvec_const(BigInt(5), 8));
        for (const char* op : {smtlib::BVSHL, smtlib::BVLSHR, smtlib::BVASHR}) {
            Term* r_si = check_equiv(th, rw, bvt, mk2(th, op, x, sh_ite), op);
            chk(r_si->is_application() && r_si->as_app()->function()->name() == smtlib::ITE,
                "shift by const ite -> ite");
        }

        Term* r_mcs = check_equiv(th, rw, bvt,
            mk2(th, smtlib::BVMUL, th.bitvec_const(BigInt(3), 8),
                mk2(th, smtlib::BVSHL, th.bitvec_const(BigInt(5), 8), x)),
            "bv_mul_const_shl");
        chk(r_mcs->is_application() && r_mcs->as_app()->function()->name() == smtlib::BVSHL,
            "bv_mul_const_shl -> bvshl");
        chk(check_equiv(th, rw, bvt,
                        mk2(th, smtlib::BVMUL, th.bitvec_const(BigInt(16), 8),
                            mk2(th, smtlib::BVSHL, th.bitvec_const(BigInt(16), 8), x)),
                        "bv_mul_const_shl zero") == th.bitvec_const(BigInt(0), 8),
            "bv_mul_const_shl 0 mod 2^8 -> 0");

        Term* r_sn = check_equiv(th, rw, bvt,
            mk2(th, smtlib::BVSHL, mk1(th, smtlib::BVNEG, x), y),
            "norm_bv_shl_neg");
        chk(r_sn->is_application() && r_sn->as_app()->function()->name() == smtlib::BVNEG,
            "norm_bv_shl_neg -> bvneg(bvshl)");
    }

    std::cout << "[PASS] test_bv_global_adder_and_shift_rewrites\n";
}

static void test_bv_extract_and_div_zero_rewrites() {
    using namespace helix::bv;
    auto chk = [](bool cond, const char* msg) {
        if (!cond) {
            std::cerr << "FAIL test_bv_extract_and_div_zero_rewrites: " << msg << "\n";
            std::abort();
        }
    };
    DefaultLogger silent;
    silent.set_loglevel(LogProxy::LOGLEVEL_OFF);
#ifdef HELIX_HAS_CADICAL
    constexpr std::string_view kBvBackend = "cadical";
#else
    constexpr std::string_view kBvBackend = "auto";
#endif
    auto mk1 = [](Theory& th, std::string_view op, Term* a) {
        Sort* s1[1] = {a->sort()};
        return th.term(th.get_function(op, s1), a);
    };
    auto mk2 = [](Theory& th, std::string_view op, Term* a, Term* b) {
        Sort* s2[2] = {a->sort(), b->sort()};
        return th.term(th.get_function(op, s2), a, b);
    };
    auto mk_ext = [](Theory& th, Term* a, uint32_t hi, uint32_t lo) {
        std::string sh = std::to_string(hi);
        std::string sl = std::to_string(lo);
        std::array<std::string_view, 2> idxs{sh, sl};
        std::array<Sort*, 1> s1{a->sort()};
        return th.term(th.get_function_with_result(smtlib::EXTRACT, idxs, nullptr, s1), a);
    };
    auto check_equiv = [&](Theory& th, BvRewriter& rw, BvTheory& bvt, Term* lhs, const char* label,
                           bool require_changed = true) -> Term* {
        Term* r = rw.rewrite(lhs, {});
        if (require_changed && r == lhs) {
            std::cerr << "FAIL test_bv_extract_and_div_zero_rewrites (not simplified): " << label << "\n";
            std::abort();
        }
        Term* diff = th.mk_not(th.mk_eq(lhs, r));
        if (bvt.solve(std::vector<Term*>{diff}, {}, kBvBackend) != BvResult::UNSAT) {
            std::cerr << "FAIL test_bv_extract_and_div_zero_rewrites (unsound): " << label << "\n";
            std::abort();
        }
        bvt.reset();
        return r;
    };

    // 1. BV_EXTRACT_AND/OR/XOR guard: push only when a child is const or extract.
    {
        Theory th(Logics::value_of("QF_BV"));
        BvRewriter rw(th);
        BvTheory bvt(th, silent);
        Sort* bv8 = th.get_bitvec_sort(8);
        Sort* bv16 = th.get_bitvec_sort(16);
        Term* x = th.term(th.declare_fun("x", {}, bv8));
        Term* y = th.term(th.declare_fun("y", {}, bv8));
        Term* w = th.term(th.declare_fun("w", {}, bv16));
        for (const char* op : {smtlib::BVAND, smtlib::BVOR, smtlib::BVXOR}) {
            Term* e_var = mk_ext(th, mk2(th, op, x, y), 6, 2);
            Term* r_var = check_equiv(th, rw, bvt, e_var, "extract bitwise vars kept", false);
            chk(r_var->is_application() && r_var->as_app()->function()->name() == smtlib::EXTRACT,
                "extract bitwise vars must not push unconditionally");

            Term* e_const = mk_ext(th, mk2(th, op, x, th.bitvec_const(BigInt(0x0f), 8)), 7, 4);
            Term* r_const = check_equiv(th, rw, bvt, e_const, "extract bitwise const pushes");
            chk(!(r_const->is_application() && r_const->as_app()->function()->name() == smtlib::EXTRACT &&
                  r_const->as_app()->param(0)->is_application() &&
                  r_const->as_app()->param(0)->as_app()->function()->name() == op),
                "extract bitwise const must simplify past bitwise op");

            Term* e_ext = mk_ext(th, mk2(th, op, x, mk_ext(th, w, 7, 0)), 5, 1);
            Term* r_ext = check_equiv(th, rw, bvt, e_ext, "extract bitwise extract pushes");
            chk(r_ext->is_application() && r_ext->as_app()->function()->name() == op,
                "extract bitwise extract must push");
        }
    }

    // 2. Guarded extract does not explode on chained bvand/ite/bvlshr (nextpoweroftwo pattern).
    {
        Theory th(Logics::value_of("QF_BV"));
        BvRewriter rw(th);
        Sort* bv64 = th.get_bitvec_sort(64);
        Term* x = th.term(th.declare_fun("x", {}, bv64));
        Term* cur = x;
        for (uint32_t k = 1; k < 64; ++k) {
            Term* ncur = mk1(th, smtlib::BVNOT, cur);
            Term* sh = th.bitvec_const(BigInt(k), 64);
            Term* cond = th.mk_eq(mk_ext(th, cur, 63, 63), th.bitvec_const(BigInt(1), 1));
            Term* ashr = th.mk_ite(cond,
                                   mk1(th, smtlib::BVNOT, mk2(th, smtlib::BVLSHR, ncur, sh)),
                                   mk2(th, smtlib::BVLSHR, cur, sh));
            cur = mk2(th, smtlib::BVAND, ncur, mk1(th, smtlib::BVNOT, ashr));
        }
        size_t before_terms = th.num_terms();
        Term* out = rw.rewrite(cur, {});
        chk(out != nullptr, "chained bvand/ite/bvlshr rewrite succeeds");
        size_t created = th.num_terms() - before_terms;
        chk(created < 20000, "chained bvand/ite/bvlshr must not blow up terms");
    }

    // 3. BV_UDIV_ZERO, BV_UDIV_SAME, BV_UREM_ZERO (incl. w=1 edge cases).
    {
        Theory th(Logics::value_of("QF_BV"));
        BvRewriter rw(th);
        BvTheory bvt(th, silent);
        for (uint32_t w : {1u, 8u}) {
            Sort* bs = th.get_bitvec_sort(w);
            Term* x = th.term(th.declare_fun("x_" + std::to_string(w), {}, bs));
            Term* z = th.bitvec_const(BigInt(0), w);
            Term* one = th.bitvec_const(BigInt(1), w);
            Term* all1 = th.bitvec_const(BigInt::pow2(w) - BigInt(1), w);

            Term* r_dz = check_equiv(th, rw, bvt, mk2(th, smtlib::BVUDIV, z, x), "bvudiv 0 x");
            chk(r_dz->is_application() && r_dz->as_app()->function()->name() == smtlib::ITE,
                "bvudiv 0 x -> ite");

            Term* r_ds = check_equiv(th, rw, bvt, mk2(th, smtlib::BVUDIV, x, x), "bvudiv x x");
            if (w == 1) chk(r_ds == all1, "bvudiv x x (w=1) -> #b1");
            else chk(r_ds->is_application() && r_ds->as_app()->function()->name() == smtlib::ITE,
                     "bvudiv x x -> ite");

            chk(check_equiv(th, rw, bvt, mk2(th, smtlib::BVUREM, z, x), "bvurem 0 x") == z,
                "bvurem 0 x -> 0");
            // Constant checks stay folded directly.
            chk(rw.rewrite(mk2(th, smtlib::BVUDIV, z, z), {}) == all1, "bvudiv 0 0 -> all1");
            chk(rw.rewrite(mk2(th, smtlib::BVUDIV, z, one), {}) == z, "bvudiv 0 1 -> 0");
        }
    }

    std::cout << "[PASS] test_bv_extract_and_div_zero_rewrites\n";
}

static void test_bv_ripple_carry_elim() {
    auto chk = [](bool cond, const char* msg) {
        if (!cond) {
            std::cerr << "FAIL test_bv_ripple_carry_elim: " << msg << "\n";
            std::abort();
        }
    };
    auto run_smt = [&](const std::string& smt) {
        struct CaptureErrLog : LogProxy {
            std::string errs;
            void log(int level, const std::string& msg) override {
                if (level <= 1) errs += msg + "\n";
            }
        } log;
        OptionMap opts(log);
        std::ostringstream out;
        HelixSolver solver(opts);
        SMTLIB2Parser parser(solver, opts, out);
        parser.parse_string(smt);
        chk(log.errs.empty(), log.errs.c_str());
        return out.str();
    };

    // 1. Wide 4096-bit ripple-carry bvsub equivalence (3-term maj + slice equalities + alias).
    {
        const uint32_t W = 4096;
        std::ostringstream ss;
        ss << "(set-logic QF_BV)\n"
           << "(declare-fun a () (_ BitVec " << W << "))\n"
           << "(declare-fun b () (_ BitVec " << W << "))\n"
           << "(declare-fun diff () (_ BitVec " << W << "))\n"
           << "(assert (= (bvsub a b) diff))\n"
           << "(declare-fun c1 () (_ BitVec " << W << "))\n"
           << "(declare-fun c1a () (_ BitVec " << W << "))\n"
           << "(declare-fun co1 () (_ BitVec " << W << "))\n"
           << "(declare-fun negb () (_ BitVec " << W << "))\n"
           << "(assert (= negb (bvxor c1 (bvxor (_ bv1 " << W << ") (bvnot b)))))\n"
           << "(assert (= co1 (bvor (bvand (_ bv1 " << W << ") c1) "
           << "(bvor (bvand (bvnot b) (_ bv1 " << W << ")) (bvand c1 (bvnot b))))))\n"
           << "(assert (= ((_ extract " << (W - 1) << " 1) c1a) ((_ extract " << (W - 2) << " 0) co1)))\n"
           << "(assert (= ((_ extract 0 0) c1a) (_ bv0 1)))\n"
           << "(assert (= c1 c1a))\n"
           << "(declare-fun c2 () (_ BitVec " << W << "))\n"
           << "(declare-fun c2a () (_ BitVec " << W << "))\n"
           << "(declare-fun co2 () (_ BitVec " << W << "))\n"
           << "(declare-fun res () (_ BitVec " << W << "))\n"
           << "(assert (= co2 (bvor (bvand negb c2) (bvor (bvand a negb) (bvand a c2)))))\n"
           << "(assert (= res (bvxor c2 (bvxor a negb))))\n"
           << "(assert (= c2 c2a))\n"
           << "(assert (= ((_ extract " << (W - 2) << " 0) co2) ((_ extract " << (W - 1) << " 1) c2a)))\n"
           << "(assert (= (_ bv0 1) ((_ extract 0 0) c2a)))\n"
           << "(assert (not (= res diff)))\n"
           << "(check-sat)\n";
        chk(run_smt(ss.str()) == "unsat\n", "4096-bit ripple-carry bvsub -> unsat");
    }

    // 2. Carry-propagate maj form (a&b)|(c&(a^b)), direct concat, symbolic 1-bit cin, exact model check!
    {
        std::string smt = R"(
(set-option :print-success false)
(set-logic QF_BV)
(set-option :produce-models true)
(declare-fun a () (_ BitVec 8))
(declare-fun b () (_ BitVec 8))
(declare-fun cin () (_ BitVec 1))
(declare-fun c () (_ BitVec 8))
(declare-fun co () (_ BitVec 8))
(declare-fun s () (_ BitVec 8))
(assert (= co (bvor (bvand a b) (bvand c (bvxor a b)))))
(assert (= s (bvxor (bvxor a b) c)))
(assert (= c (concat ((_ extract 6 0) co) cin)))
(assert (= a #x3b))
(assert (= b #x47))
(assert (= cin #b1))
(assert (= s #x83))
(check-sat)
(get-value (s c co))
)";
        std::string out = run_smt(smt);
        chk(out.find("sat\n") == 0, "carry-propagate maj + symbolic cin SAT");
        chk(out.find("(_ bv131 8)") != std::string::npos &&
            out.find("(_ bv255 8)") != std::string::npos &&
            out.find("(_ bv127 8)") != std::string::npos,
            ("exact model reconstruction for s/c/co got: " + out).c_str());
    }

    std::cout << "[PASS] test_bv_ripple_carry_elim\n";
}

static void test_bv_and_ite_zero_and_shifted_interval() {
    auto chk = [](bool cond, const char* msg) {
        if (!cond) {
            std::cerr << "FAIL test_bv_and_ite_zero_and_shifted_interval: " << msg << "\n";
            std::abort();
        }
    };
    auto run_smt = [&](const std::string& smt) {
        struct CaptureErrLog : LogProxy {
            std::string errs;
            void log(int level, const std::string& msg) override {
                if (level <= 1) errs += msg + "\n";
            }
        } log;
        OptionMap opts(log);
        std::ostringstream out;
        HelixSolver solver(opts);
        SMTLIB2Parser parser(solver, opts, out);
        parser.parse_string(smt);
        chk(log.errs.empty(), log.errs.c_str());
        return out.str();
    };

    // 1. Contiguous high-bits mask and bounded constant-leaf ITE lifting for (= (bvand x mask) 0).
    {
        std::string smt = R"(
(set-logic QF_BV)
(declare-fun x () (_ BitVec 11))
(declare-fun k () (_ BitVec 11))
(define-fun topmask ((m (_ BitVec 11))) (_ BitVec 11)
  (ite (= (_ bv1 11) m) (_ bv1024 11)
  (ite (= (_ bv2 11) m) (_ bv1536 11)
  (ite (= (_ bv3 11) m) (_ bv1792 11)
  (ite (= (_ bv4 11) m) (_ bv1920 11) (_ bv0 11))))))
(define-fun ref ((a (_ BitVec 11)) (m (_ BitVec 11))) Bool
  (or (and (= m (_ bv1 11)) (= ((_ extract 10 10) a) (_ bv0 1)))
      (and (= m (_ bv2 11)) (= ((_ extract 10 9) a) (_ bv0 2)))
      (and (= m (_ bv3 11)) (= ((_ extract 10 8) a) (_ bv0 3)))
      (and (= m (_ bv4 11)) (= ((_ extract 10 7) a) (_ bv0 4)))
      (and (distinct m (_ bv1 11)) (distinct m (_ bv2 11))
           (distinct m (_ bv3 11)) (distinct m (_ bv4 11)))))
(assert (distinct (= (bvand x (topmask k)) (_ bv0 11)) (ref x k)))
(check-sat)
)";
        chk(run_smt(smt) == "unsat\n", "bvand with constant-leaf topmask ITE equals extract prefix checks");
    }

    // 2. Non-contiguous mask equivalence sanity.
    {
        std::string smt = R"(
(set-logic QF_BV)
(declare-fun x () (_ BitVec 8))
(assert (distinct (= (bvand x #b01110000) #x00) (= ((_ extract 6 4) x) #b000)))
(check-sat)
)";
        chk(run_smt(smt) == "unsat\n", "bvand contiguous middle mask equals extract");
    }

    // 3. Shifted interval propagation (bound-proved non-wrapping): c0 <= lo <= hi < 2^w.
    {
        std::string smt = R"(
(set-logic QF_BV)
(declare-fun x () (_ BitVec 64))
(define-fun base () (_ BitVec 64) (_ bv140133954569888 64))
(define-fun ptr () (_ BitVec 64) (bvadd base (bvmul (_ bv2 64) ((_ zero_extend 56) ((_ extract 7 0) x)))))
(assert (bvule (_ bv140133954569900 64) ptr))
(assert (bvule ptr (_ bv140133954569920 64)))
(assert (ite (bvult ptr (_ bv140133954569890 64)) true
        (ite (bvugt ptr (_ bv140133954569930 64)) true
        (bvugt ((_ extract 7 0) x) (_ bv16 8)))))
(check-sat)
)";
        chk(run_smt(smt) == "unsat\n", "shifted interval prop folds out-of-range and translates in-range");
    }

    // 4. Shifted interval propagation via intrinsic upper bound when lo < c0.
    {
        std::string smt = R"(
(set-logic QF_BV)
(declare-fun x () (_ BitVec 8))
(define-fun y () (_ BitVec 64) (bvadd (_ bv140133921092240 64) (bvmul (_ bv8 64) ((_ zero_extend 56) (bvand x (_ bv63 8))))))
(assert (bvuge y (_ bv140133921092000 64)))
(assert (bvule y (_ bv140133921092900 64)))
(assert (bvult y (_ bv140133921092240 64)))
(check-sat)
)";
        chk(run_smt(smt) == "unsat\n", "intrinsic upper bound proves c0 + base cannot underflow below c0");
    }

    // 5. Wraparound counterexample: lo < c0 and base unbounded => MUST remain SAT!
    {
        std::string smt = R"(
(set-logic QF_BV)
(declare-fun x () (_ BitVec 8))
(define-fun y () (_ BitVec 8) (bvadd (_ bv200 8) x))
(assert (bvule (_ bv10 8) y))
(assert (bvule y (_ bv250 8)))
(assert (bvult y (_ bv200 8)))
(check-sat)
)";
        chk(run_smt(smt) == "sat\n", "wraparound case must NOT fold y < c0 to false");
    }

    // 6. Empty top-level unsigned interval => UNSAT.
    {
        std::string smt = R"(
(set-logic QF_BV)
(declare-fun x () (_ BitVec 32))
(assert (bvule (_ bv50 32) x))
(assert (bvule x (_ bv40 32)))
(check-sat)
)";
        chk(run_smt(smt) == "unsat\n", "empty unsigned interval -> unsat");
    }

    std::cout << "[PASS] test_bv_and_ite_zero_and_shifted_interval\n";
}

static void test_bv_udiv_urem_galois_rewrites() {
    auto chk = [](bool cond, const char* msg) {
        if (!cond) {
            std::cerr << "FAIL test_bv_udiv_urem_galois_rewrites: " << msg << "\n";
            std::abort();
        }
    };
    auto run_smt = [&](const std::string& smt) {
        struct CaptureErrLog : LogProxy {
            std::string errs;
            void log(int level, const std::string& msg) override {
                if (level <= 1) errs += msg + "\n";
            }
        } log;
        OptionMap opts(log);
        std::ostringstream out;
        HelixSolver solver(opts);
        SMTLIB2Parser parser(solver, opts, out);
        parser.parse_string(smt);
        chk(log.errs.empty(), log.errs.c_str());
        return out.str();
    };
    const char* cases[] = {
        "(assert (distinct (bvugt x2 (bvudiv x1 (bvnot x1))) (bvult x1 (bvnot (bvudiv x1 x2)))))",
        "(assert (distinct (bvurem x2 (bvudiv x2 x1)) (bvurem (bvurem x2 x1) (bvudiv x2 x1))))",
        "(assert (distinct (bvurem (bvnot x2) x1) (bvurem (bvnot (bvurem x2 x1)) x1)))",
        "(assert (distinct (bvuge (bvudiv x1 x2) (bvmul x1 x1)) (bvule x2 (bvudiv x1 (bvmul x1 x1)))))",
        "(assert (distinct (bvadd (bvnot x1) (bvurem x1 x2)) (bvnot (bvmul (bvudiv x1 x2) x2))))",
        "(assert (distinct (bvsub x1 (bvurem x1 x2)) (bvmul (bvudiv x1 x2) x2)))",
    };
    for (const char* c : cases) {
        std::string smt = std::string("(set-logic QF_BV)\n"
                                      "(declare-fun x1 () (_ BitVec 512))\n"
                                      "(declare-fun x2 () (_ BitVec 512))\n") +
                          c + "\n(check-sat)\n";
        chk(run_smt(smt) == "unsat\n", c);
    }
    std::cout << "[PASS] test_bv_udiv_urem_galois_rewrites\n";
}

static void test_bv_yices2_quick_wins() {
    using namespace helix::bv;
    auto chk = [](bool cond, const char* msg) {
        if (!cond) {
            std::cerr << "FAIL test_bv_yices2_quick_wins: " << msg << "\n";
            std::abort();
        }
    };
    // 1. AigCnfEncoder: 6-clause propagation-complete ITE.
#ifdef HELIX_HAS_CADICAL
    {
        DefaultLogger silent;
        silent.set_loglevel(LogProxy::LOGLEVEL_OFF);
        Theory th(Logics::value_of("QF_BV"));
        // Verify ITE consensus clauses unit-propagate sv when t == e (c unassigned).
        for (int val = 0; val <= 1; ++val) {
            auto sat = make_sat_solver("cadical", th, silent);
            AigMgr mgr;
            AigLit c = mgr.mk_var(), t = mgr.mk_var(), e = mgr.mk_var();
            AigLit ite = mgr.mk_ite(c, t, e);
            AigCnfEncoder enc(mgr, *sat);
            int32_t sv = enc.encode(ite);
            int32_t st = enc.encode(t);
            int32_t se = enc.encode(e);
            sat->add_clause({val ? st : -st});
            sat->add_clause({val ? se : -se});
            sat->simplify();
            chk(sat->fixed(sv) == (val ? 1 : -1),
                "match_ite consensus clauses propagate sv when t == e with c unassigned");
        }
    }
#endif

    // 2. BitBlaster: exhaustive bv_eq / bv_ult / bv_slt / bv_smod + MSB-cut + shifter fixed_part.
    {
        auto eval_aig = [](const AigMgr& mgr, AigLit root, const std::vector<bool>& vals) -> bool {
            std::vector<uint8_t> memo(mgr.num_nodes(), 2);
            std::function<bool(AigLit)> go = [&](AigLit l) -> bool {
                if (l == AIG_TRUE) return true;
                if (l == AIG_FALSE) return false;
                AigLit p = aig_var(l);
                size_t idx = static_cast<size_t>(p - 2);
                bool v;
                if (memo[idx] != 2) {
                    v = (memo[idx] != 0);
                } else {
                    const auto& n = mgr.node(p);
                    if (n.is_input()) v = vals[idx];
                    else v = go(n.left) && go(n.right);
                    memo[idx] = v ? 1 : 0;
                }
                return aig_is_neg(l) ? !v : v;
            };
            return go(root);
        };
        auto eval_bits = [&](const AigMgr& mgr, const Bits& bs, const std::vector<bool>& vals) -> uint32_t {
            uint32_t r = 0;
            for (size_t i = 0; i < bs.size(); ++i) {
                if (eval_aig(mgr, bs[i], vals)) r |= (1u << i);
            }
            return r;
        };

        // 2a. Exhaustive equivalence of bv_eq, bv_ult, bv_slt, bv_smod for widths 1..4.
        for (uint32_t w = 1; w <= 4; ++w) {
            AigMgr mgr;
            BitBlaster bb(mgr);
            Bits a = bb.bv_var(w), b = bb.bv_var(w);
            AigLit eq_l = bb.bv_eq(a, b);
            AigLit ult_l = bb.bv_ult(a, b);
            AigLit slt_l = bb.bv_slt(a, b);
            Bits smod_b = bb.bv_smod(a, b);
            uint32_t mask = (1u << w) - 1u;
            int32_t sign_bit = static_cast<int32_t>(1u << (w - 1));
            auto to_signed = [&](uint32_t x) -> int32_t {
                return (x & static_cast<uint32_t>(sign_bit))
                           ? static_cast<int32_t>(x) - static_cast<int32_t>(1u << w)
                           : static_cast<int32_t>(x);
            };
            std::vector<bool> vals(mgr.num_nodes(), false);
            for (uint32_t av = 0; av < (1u << w); ++av) {
                for (uint32_t bv = 0; bv < (1u << w); ++bv) {
                    for (uint32_t i = 0; i < w; ++i) {
                        vals[static_cast<size_t>(aig_var(a[i]) - 2)] = ((av >> i) & 1u) != 0;
                        vals[static_cast<size_t>(aig_var(b[i]) - 2)] = ((bv >> i) & 1u) != 0;
                    }
                    chk(eval_aig(mgr, eq_l, vals) == (av == bv), "bv_eq exhaustive match");
                    chk(eval_aig(mgr, ult_l, vals) == (av < bv), "bv_ult exhaustive match");
                    chk(eval_aig(mgr, slt_l, vals) == (to_signed(av) < to_signed(bv)), "bv_slt exhaustive match");
                    int32_t sa = to_signed(av), sb = to_signed(bv);
                    int32_t ref_smod = 0;
                    if (sb == 0) {
                        ref_smod = sa;
                    } else {
                        int32_t aa = sa < 0 ? -sa : sa;
                        int32_t ab = sb < 0 ? -sb : sb;
                        int32_t u = aa % ab;
                        if (u == 0) ref_smod = 0;
                        else if (sa >= 0 && sb >= 0) ref_smod = u;
                        else if (sa < 0 && sb >= 0) ref_smod = -u + sb;
                        else if (sa >= 0 && sb < 0) ref_smod = u + sb;
                        else ref_smod = -u;
                    }
                    uint32_t expected_smod = static_cast<uint32_t>(ref_smod) & mask;
                    chk(eval_bits(mgr, smod_b, vals) == expected_smod, "bv_smod exhaustive match");
                }
            }
        }

        // 2b. MSB-cut & zero-alloc bv_eq short-circuit.
        {
            AigMgr mgr;
            BitBlaster bb(mgr);
            Bits a = bb.bv_var(8), b = bb.bv_var(8);
            b[7] = mgr.mk_not(a[7]);
            size_t before = mgr.num_nodes();
            chk(bb.bv_eq(a, b) == AIG_FALSE, "bv_eq short-circuits on complementary MSB");
            chk(mgr.num_nodes() == before, "bv_eq short-circuit allocates 0 AIG nodes");
            chk(bb.bv_ult(a, b) == b[7], "bv_ult MSB-cut returns b[7] with 0 AIG nodes");
            chk(bb.bv_slt(a, b) == a[7], "bv_slt MSB-cut returns a[7] with 0 AIG nodes");
            chk(mgr.num_nodes() == before, "bv_ult/bv_slt MSB-cut allocates 0 AIG nodes");
        }

        // 2c. Shifter fixed_part extraction + overflow on non-power-of-2 width (w=6).
        {
            AigMgr mgr;
            BitBlaster bb(mgr);
            Bits a = bb.bv_var(6);
            AigLit v0 = mgr.mk_var();
            // Shift amount = 6 + v0 (fixed_part = 2 + 4 = 6 >= w=6): unconditional overflow, 0 new gates!
            Bits sh_ovf = {v0, AIG_TRUE, AIG_TRUE, AIG_FALSE, AIG_FALSE, AIG_FALSE};
            size_t before = mgr.num_nodes();
            Bits shl_ovf = bb.bv_shl(a, sh_ovf);
            Bits lshr_ovf = bb.bv_lshr(a, sh_ovf);
            Bits ashr_ovf = bb.bv_ashr(a, sh_ovf);
            chk(mgr.num_nodes() == before, "shifter fixed_part >= w allocates 0 AIG nodes");
            for (size_t i = 0; i < 6; ++i) {
                chk(shl_ovf[i] == AIG_FALSE, "bv_shl fixed_part >= w is 0");
                chk(lshr_ovf[i] == AIG_FALSE, "bv_lshr fixed_part >= w is 0");
                chk(ashr_ovf[i] == a[5], "bv_ashr fixed_part >= w is sign bit");
            }

            // Mixed partial-constant shift: b = {v0, TRUE, v2, FALSE, FALSE, FALSE} => shift in {2,3,6,7}.
            AigLit v2 = mgr.mk_var();
            Bits sh_mix = {v0, AIG_TRUE, v2, AIG_FALSE, AIG_FALSE, AIG_FALSE};
            Bits shl_mix = bb.bv_shl(a, sh_mix);
            Bits lshr_mix = bb.bv_lshr(a, sh_mix);
            Bits ashr_mix = bb.bv_ashr(a, sh_mix);
            std::vector<bool> vals(mgr.num_nodes(), false);
            for (uint32_t av : {0u, 1u, 0x15u, 0x2au, 0x3fu}) {
                for (uint32_t sv0 = 0; sv0 <= 1; ++sv0) {
                    for (uint32_t sv2 = 0; sv2 <= 1; ++sv2) {
                        for (uint32_t i = 0; i < 6; ++i)
                            vals[static_cast<size_t>(aig_var(a[i]) - 2)] = ((av >> i) & 1u) != 0;
                        vals[static_cast<size_t>(aig_var(v0) - 2)] = (sv0 != 0);
                        vals[static_cast<size_t>(aig_var(v2) - 2)] = (sv2 != 0);
                        uint32_t sh = 2u + sv0 + (sv2 << 2);
                        uint32_t ref_shl = (sh >= 6) ? 0u : ((av << sh) & 0x3fu);
                        uint32_t ref_lshr = (sh >= 6) ? 0u : (av >> sh);
                        uint32_t ref_ashr = (sh >= 6) ? ((av & 0x20u) ? 0x3fu : 0u)
                                                      : (((av & 0x20u) ? ((av >> sh) | (0x3fu << (6 - sh))) : (av >> sh)) & 0x3fu);
                        chk(eval_bits(mgr, shl_mix, vals) == ref_shl, "bv_shl mixed fixed_part exact");
                        chk(eval_bits(mgr, lshr_mix, vals) == ref_lshr, "bv_lshr mixed fixed_part exact");
                        chk(eval_bits(mgr, ashr_mix, vals) == ref_ashr, "bv_ashr mixed fixed_part exact");
                    }
                }
            }
        }
    }

    // Helper for end-to-end SMT-LIB2 runs.
    auto run_smt = [&](const std::string& smt) -> std::string {
        struct CaptureErrLog : LogProxy {
            std::string errs;
            void log(int level, const std::string& msg) override {
                if (level <= 1) errs += msg + "\n";
            }
        } log;
        OptionMap opts(log);
        std::ostringstream out;
        HelixSolver solver(opts);
        SMTLIB2Parser parser(solver, opts, out);
        chk(parser.parse_string(smt) == 0, "parse_string ok");
        chk(log.errs.empty(), log.errs.c_str());
        return out.str();
    };

    // 3. Lazy BV ops with level-0 sat_->fixed() bit folding (64-bit mul/div/smod + push/pop + LRAT).
    {
        // Clauses force y = 8 at SAT level-0 without syntactic (= y #x...) substitution,
        // exercising fold_fixed + pow2 shortcut inside blast_lazy_bv_op.
        std::string smt =
            "(set-option :produce-models true)\n"
            "(set-logic QF_BV)\n"
            "(declare-const x (_ BitVec 64))\n"
            "(declare-const y (_ BitVec 64))\n"
            "(assert (bvule y #x0000000000000008))\n"
            "(assert (bvuge y #x0000000000000008))\n"
            "(assert (bvugt x #x0000000000000010))\n"
            "(assert (bvult x #x0000000000000100))\n"
            "(push 1)\n"
            "(assert (distinct (bvmul x y) (bvshl x #x0000000000000003)))\n"
            "(check-sat)\n"
            "(pop 1)\n"
            "(push 1)\n"
            "(assert (distinct (bvudiv x y) (bvlshr x #x0000000000000003)))\n"
            "(check-sat)\n"
            "(pop 1)\n"
            "(push 1)\n"
            "(assert (= (bvsmod (bvneg x) y) #x0000000000000003))\n"
            "(check-sat)\n"
            "(pop 1)\n";
        chk(run_smt(smt) == "unsat\nunsat\nsat\n",
            "lazy 64-bit mul/udiv/smod with level-0 fixed bits + push/pop");

#ifdef HELIX_HAS_CADICAL
        // Verify LRAT proof remains valid on 64-bit lazy bvsmod (fold_fixed disabled in LRAT mode).
        {
            struct CaptureErrLog : LogProxy {
                std::string errs;
                void log(int level, const std::string& msg) override {
                    if (level <= 1) errs += msg + "\n";
                }
            } log;
            OptionMap opts(log);
            std::ostringstream out;
            HelixSolver solver(opts);
            SMTLIB2Parser parser(solver, opts, out);
            std::string lrat_smt =
                "(set-option :produce-proofs true)\n"
                "(set-option :proof-check-mode true)\n"
                "(set-option :proof-format lrat)\n"
                "(set-logic QF_BV)\n"
                "(declare-const x (_ BitVec 40))\n"
                "(declare-const y (_ BitVec 40))\n"
                "(assert (bvule y #x0000000005))\n"
                "(assert (bvuge y #x0000000005))\n"
                "(assert (bvugt x #x0000000000))\n"
                "(assert (bvult x #x0000000005))\n"
                "(assert (distinct (bvsmod x y) x))\n"
                "(check-sat)\n";
            chk(parser.parse_string(lrat_smt) == 0 && log.errs.empty(), "lrat lazy bvsmod parse ok");
            chk(out.str().find("unsat") != std::string::npos, "lrat lazy bvsmod unsat");
            chk(solver.bv_theory() && solver.bv_theory()->lrat_mode(), "lrat mode active");
            std::string err;
            LratStats st;
            chk(verify_lrat_indexed(solver.bv_theory()->traced_original_clauses(),
                                    solver.bv_theory()->last_lrat_proof(),
                                    solver.bv_theory()->last_sat_assumptions(),
                                    err, &st),
                ("lrat lazy bvsmod verify failed: " + err).c_str());
        }
#endif
    }

    // 4. InSearchOpaqueChecker: single-bit BV/Bool UF congruence + Array select congruence + push/pop.
    {
        // 4a. QF_UFBV: opaque transitivity -> BV-returning UF, Bool-returning UF, mixed-arg UF.
        std::string ufbv_smt =
            "(set-logic QF_UFBV)\n"
            "(declare-sort U 0)\n"
            "(declare-const a U)\n"
            "(declare-const b U)\n"
            "(declare-const c U)\n"
            "(declare-const k (_ BitVec 16))\n"
            "(declare-fun f (U) (_ BitVec 32))\n"
            "(declare-fun p (U) Bool)\n"
            "(declare-fun g (U (_ BitVec 16)) (_ BitVec 32))\n"
            "(assert (= a b))\n"
            "(push 1)\n"
            "(assert (= b c))\n"
            "(assert (not (= (f a) (f c))))\n"
            "(check-sat)\n"
            "(pop 1)\n"
            "(push 1)\n"
            "(assert (= b c))\n"
            "(assert (p a))\n"
            "(assert (not (p c)))\n"
            "(check-sat)\n"
            "(pop 1)\n"
            "(push 1)\n"
            "(assert (= b c))\n"
            "(assert (= (bvand (g a k) #x00000001) #x00000001))\n"
            "(assert (= (bvand (g c k) #x00000001) #x00000000))\n"
            "(check-sat)\n"
            "(pop 1)\n"
            "(push 1)\n"
            "(assert (not (= (f a) (f c))))\n"
            "(assert (p a))\n"
            "(assert (not (p c)))\n"
            "(check-sat)\n"
            "(pop 1)\n";
        chk(run_smt(ufbv_smt) == "unsat\nunsat\nunsat\nsat\n",
            "QF_UFBV single-bit BV/Bool/mixed-arg UF congruence + push/pop");

        // 4b. QF_AUFBV: array equality transitivity + BV/Bool select congruence + push/pop.
        std::string aufbv_smt =
            "(set-logic QF_AUFBV)\n"
            "(declare-sort U 0)\n"
            "(declare-const a1 (Array U (_ BitVec 32)))\n"
            "(declare-const a2 (Array U (_ BitVec 32)))\n"
            "(declare-const a3 (Array U (_ BitVec 32)))\n"
            "(declare-const u1 U)\n"
            "(declare-const u2 U)\n"
            "(declare-const b1 (Array (_ BitVec 8) Bool))\n"
            "(declare-const b2 (Array (_ BitVec 8) Bool))\n"
            "(declare-const idx (_ BitVec 8))\n"
            "(assert (= a1 a2))\n"
            "(push 1)\n"
            "(assert (= a2 a3))\n"
            "(assert (= u1 u2))\n"
            "(assert (distinct (select a1 u1) (select a3 u2)))\n"
            "(check-sat)\n"
            "(pop 1)\n"
            "(push 1)\n"
            "(assert (= b1 b2))\n"
            "(assert (select b1 idx))\n"
            "(assert (not (select b2 idx)))\n"
            "(check-sat)\n"
            "(pop 1)\n"
            "(push 1)\n"
            "(assert (distinct (select a1 u1) (select a3 u2)))\n"
            "(assert (select b1 idx))\n"
            "(assert (not (select b2 idx)))\n"
            "(check-sat)\n"
            "(pop 1)\n";
        chk(run_smt(aufbv_smt) == "unsat\nunsat\nsat\n",
            "QF_AUFBV single-bit BV/Bool select congruence + push/pop");
    }

    std::cout << "[PASS] test_bv_yices2_quick_wins\n";
}

int run_bv_tests() {
    test_bv_four_phases();
    test_bv_merge_table();
    test_bv_array_model_and_lshr_regressions();
    test_bv_ashr_core_routing_and_const_regressions();
    test_bv_intro_pow2();
    test_bv_phase1_rewrites();
    test_bv_phase2_normalize_and_subst();
    test_bv_phase3_abstraction_lemmas();
    test_bv_phase4_qe_and_arrays();
    test_bv_linear_array_solver();
    test_bv_step2_preproc_and_gauss();
    test_bv_step3_aig_abstract_and_sls();
    test_bv_step4_quant_mbqi();
    test_bv_step5_distinct_n_ite_and_ipasir_up();
    test_bv_step6_sat_profiles_and_factory();
    test_cadical_lrat_and_bv_proofs();
    test_bv_to_int_model_reconstruction();
    test_bv_qfabv_perf_regressions();
    test_bv_qfbv_perf_regressions();
    test_bv_qfabv_perf_regressions_r2();
    test_bv_qfabv_perf_regressions_r3();
    test_bv_bitwuzla_parity_rewrites();
    test_bv_global_adder_and_shift_rewrites();
    test_bv_extract_and_div_zero_rewrites();
    test_bv_ripple_carry_elim();
    test_bv_and_ite_zero_and_shifted_interval();
    test_bv_udiv_urem_galois_rewrites();
    test_bv_yices2_quick_wins();
    std::cout << "All bv tests passed!\n";
    return 0;
}
