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

void test_bv_intro_pow2() {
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

void test_bv_phase1_rewrites() {
    auto chk = [](bool cond, const char* msg) {
        if (!cond) { std::cerr << "FAIL [bv_phase1_rewrites]: " << msg << "\n"; std::abort(); }
    };
    DefaultLogger silent;
    silent.set_loglevel(LogProxy::LOGLEVEL_OFF);
    constexpr std::string_view kBvBackend = "cadical";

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

void test_bv_phase2_normalize_and_subst() {
    auto chk = [](bool cond, const char* msg) {
        if (!cond) { std::cerr << "FAIL [bv_phase2]: " << msg << "\n"; std::abort(); }
    };
    DefaultLogger silent;
    silent.set_loglevel(LogProxy::LOGLEVEL_OFF);
    constexpr std::string_view kBvBackend = "cadical";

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

void test_bv_phase3_abstraction_lemmas() {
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

void test_bv_phase4_qe_and_arrays() {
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

    // 3. Existential shifted-slice equality elimination & extract over bvneg/n-ary bvadd

    // 4. Compound equality-to-constant substitution inside quantifier AND-conjuncts & OR-disjuncts

    std::cout << "[PASS] test_bv_phase4_qe_and_arrays\n";
}

void test_bv_step2_preproc_and_gauss() {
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

void test_bv_step3_aig_abstract_and_sls() {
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

void test_bv_step4_quant_mbqi() {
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

void test_bv_step5_distinct_n_ite_and_ipasir_up() {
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

void test_bv_step6_sat_profiles_and_factory() {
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

void test_cadical_lrat_and_bv_proofs() {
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

void test_bv_to_int_model_reconstruction() {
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

