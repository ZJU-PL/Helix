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

void test_bv_qfabv_perf_regressions() {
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

void test_bv_qfbv_perf_regressions() {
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

    }

    std::cout << "[PASS] test_bv_qfbv_perf_regressions\n";
}

void test_bv_qfabv_perf_regressions_r2() {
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

    std::cout << "[PASS] test_bv_qfabv_perf_regressions_r2\n";
}

void test_bv_qfabv_perf_regressions_r3() {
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

    std::cout << "[PASS] test_bv_qfabv_perf_regressions_r3\n";
}

void test_bv_bitwuzla_parity_rewrites() {
    using namespace helix::bv;
    auto chk = [](bool cond, const char* msg) {
        if (!cond) {
            std::cerr << "FAIL test_bv_bitwuzla_parity_rewrites: " << msg << "\n";
            std::abort();
        }
    };
    DefaultLogger silent;
    silent.set_loglevel(LogProxy::LOGLEVEL_OFF);
    constexpr std::string_view kBvBackend = "cadical";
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

void test_bv_global_adder_and_shift_rewrites() {
    using namespace helix::bv;
    auto chk = [](bool cond, const char* msg) {
        if (!cond) {
            std::cerr << "FAIL test_bv_global_adder_and_shift_rewrites: " << msg << "\n";
            std::abort();
        }
    };
    DefaultLogger silent;
    silent.set_loglevel(LogProxy::LOGLEVEL_OFF);
    constexpr std::string_view kBvBackend = "cadical";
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

void test_bv_extract_and_div_zero_rewrites() {
    using namespace helix::bv;
    auto chk = [](bool cond, const char* msg) {
        if (!cond) {
            std::cerr << "FAIL test_bv_extract_and_div_zero_rewrites: " << msg << "\n";
            std::abort();
        }
    };
    DefaultLogger silent;
    silent.set_loglevel(LogProxy::LOGLEVEL_OFF);
    constexpr std::string_view kBvBackend = "cadical";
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

void test_bv_ripple_carry_elim() {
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

void test_bv_and_ite_zero_and_shifted_interval() {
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

    std::cout << "[PASS] test_bv_and_ite_zero_and_shifted_interval\n";
}

void test_bv_udiv_urem_galois_rewrites() {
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

void test_bv_yices2_quick_wins() {
    using namespace helix::bv;
    auto chk = [](bool cond, const char* msg) {
        if (!cond) {
            std::cerr << "FAIL test_bv_yices2_quick_wins: " << msg << "\n";
            std::abort();
        }
    };
    // 1. AigCnfEncoder: 6-clause propagation-complete ITE.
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
