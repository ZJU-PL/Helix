#include "logic/bigint.hpp"
#include "logic/logics.hpp"
#include "logic/print_term.hpp"
#include "logic/rational.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/theory.hpp"
#include "option/option_map.hpp"
#include "smtlib2/helix_solver.hpp"
#include "smtlib2/smtlib2_parser.hpp"
#include "theory/bv/bv_rewriter.hpp"
#include "theory/fp/fp_rewriter.hpp"
#include "theory/fp/fp_value.hpp"
#include "theory/fp/rounding_mode.hpp"
#include "util/logger.hpp"

#include <cstdlib>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

using namespace helix;

namespace {

void chk(bool cond, const char* msg) {
    if (!cond) {
        std::cerr << "FAIL test_fp: " << msg << "\n";
        std::abort();
    }
}

void chk_s(bool cond, const std::string& msg) {
    if (!cond) {
        std::cerr << "FAIL test_fp: " << msg << "\n";
        std::abort();
    }
}

std::string run_smt(const std::string& script, bool model_check = true) {
    struct CaptureErrLog : LogProxy {
        std::string errs;
        void log(int level, const std::string& msg) override {
            if (level <= 1) errs += msg + "\n";
        }
    } log;
    OptionMap opts(log);
    if (model_check) {
        opts.set(":model-check-mode", true);
    }
    HelixSolver solver(opts);
    std::ostringstream out;
    SMTLIB2Parser parser(solver, opts, out);
    int rc = parser.parse_string(script);
    chk_s(rc == 0 && log.errs.empty(), "run_smt error (rc=" + std::to_string(rc) + "): " + log.errs + " | out=" + out.str());
    return out.str();
}

bool smt_rejects(const std::string& script) {
    struct CaptureErrLog : LogProxy {
        std::string errs;
        void log(int level, const std::string& msg) override {
            if (level <= 1) errs += msg + "\n";
        }
    } log;
    OptionMap opts(log);
    HelixSolver solver(opts);
    std::ostringstream out;
    SMTLIB2Parser parser(solver, opts, out);
    try {
        int rc = parser.parse_string(script);
        return rc != 0 || !log.errs.empty() || out.str().find("(error") != std::string::npos;
    } catch (const std::exception&) {
        return true;
    }
}

std::string trim(std::string s) {
    while (!s.empty() && (s.back() == '\n' || s.back() == '\r' || s.back() == ' ')) s.pop_back();
    size_t i = 0;
    while (i < s.size() && (s[i] == '\n' || s[i] == '\r' || s[i] == ' ')) ++i;
    return s.substr(i);
}

constexpr fp::RoundingMode kAllRMs[5] = {
    fp::RoundingMode::RNE,
    fp::RoundingMode::RNA,
    fp::RoundingMode::RTP,
    fp::RoundingMode::RTN,
    fp::RoundingMode::RTZ,
};

// =========================================================================
// 1. Exhaustive MPFR vs SymFPU concrete cross-check
// =========================================================================
void test_fp_value_exhaustive_mpfr_vs_symfpu() {
    using fp::FpValue;
    using fp::RoundingMode;

    // 1a. Exhaustive (2,2) [16 bit patterns] and (2,3) [32 bit patterns]
    for (auto [eb, sb] : std::vector<std::pair<uint32_t, uint32_t>>{{2, 2}, {2, 3}}) {
        uint32_t n = 1u << (eb + sb);
        std::vector<FpValue> vals;
        vals.reserve(n);
        for (uint32_t i = 0; i < n; ++i) {
            vals.emplace_back(eb, sb, BigInt(static_cast<uint64_t>(i)));
        }

        // Unary ops & classifications
        for (uint32_t i = 0; i < n; ++i) {
            const FpValue& a = vals[i];
            // Mutual exclusivity of classification predicates
            int cls = (a.is_nan() ? 1 : 0) + (a.is_inf() ? 1 : 0) + (a.is_zero() ? 1 : 0) +
                      (a.is_normal() ? 1 : 0) + (a.is_subnormal() ? 1 : 0);
            chk(cls == 1, "exactly one FP classification predicate must hold");
            if (a.is_nan()) {
                chk(!a.is_pos() && !a.is_neg(), "NaN is neither positive nor negative");
                chk(a.as_ieee_bv() == FpValue::nan(eb, sb).as_ieee_bv(), "NaN canonicalized");
                chk(!a.fp_eq(a), "NaN != NaN under fp.eq");
            } else {
                chk(a.is_pos() != a.is_neg(), "non-NaN is strictly pos or neg");
                chk(a.fp_eq(a), "non-NaN equals itself under fp.eq");
            }
            chk(a.fp_neg().fp_neg() == a, "double negation identity");
            chk(a.fp_abs().fp_abs() == a.fp_abs(), "abs idempotence");

            for (RoundingMode rm : kAllRMs) {
                chk(a.fp_sqrt(rm) == a.symfpu_sqrt(rm), "sqrt MPFR vs SymFPU");
                chk(a.fp_rti(rm) == a.symfpu_rti(rm), "rti MPFR vs SymFPU");
            }
        }

        // Binary ops: add, sub, mul, div, rem, min, max, comparisons
        for (uint32_t i = 0; i < n; ++i) {
            for (uint32_t j = 0; j < n; ++j) {
                const FpValue& a = vals[i];
                const FpValue& b = vals[j];
                chk(a.fp_rem(b) == a.symfpu_rem(b), "rem MPFR vs SymFPU");
                chk(a.fp_lt(b) == (a.fp_leq(b) && !a.fp_eq(b)), "lt <=> leq & !eq");
                chk(a.fp_gt(b) == b.fp_lt(a), "gt <=> swapped lt");
                chk(a.fp_geq(b) == b.fp_leq(a), "geq <=> swapped leq");
                for (RoundingMode rm : kAllRMs) {
                    chk(a.fp_add(rm, b) == a.symfpu_add(rm, b), "add MPFR vs SymFPU");
                    chk(a.fp_sub(rm, b) == a.symfpu_add(rm, b.fp_neg()), "sub MPFR vs SymFPU");
                    chk(a.fp_mul(rm, b) == a.symfpu_mul(rm, b), "mul MPFR vs SymFPU");
                    chk(a.fp_div(rm, b) == a.symfpu_div(rm, b), "div MPFR vs SymFPU");
                }
            }
        }
    }

    // 1b. Exhaustive FMA on (2,2): 16 * 16 * 16 * 5 = 20,480 cases
    {
        std::vector<FpValue> v22;
        for (uint32_t i = 0; i < 16; ++i) v22.emplace_back(2, 2, BigInt(static_cast<uint64_t>(i)));
        for (const auto& a : v22) {
            for (const auto& b : v22) {
                for (const auto& c : v22) {
                    for (RoundingMode rm : kAllRMs) {
                        chk(a.fp_fma(rm, b, c) == a.symfpu_fma(rm, b, c),
                            "fma (2,2) exhaustive MPFR vs SymFPU");
                    }
                }
            }
        }
    }

    // 1c. Format conversions: widening (2,3)->(3,5), narrowing (3,5)->(2,2) & (3,5)->(2,3)
    {
        for (uint32_t i = 0; i < 32; ++i) {
            FpValue a(2, 3, BigInt(static_cast<uint64_t>(i)));
            for (RoundingMode rm : kAllRMs) {
                chk(FpValue::from_fp(3, 5, rm, a) == FpValue::symfpu_from_fp(3, 5, rm, a),
                    "widening from_fp MPFR vs SymFPU");
            }
        }
        for (uint32_t i = 0; i < 256; ++i) {
            FpValue a(3, 5, BigInt(static_cast<uint64_t>(i)));
            for (RoundingMode rm : kAllRMs) {
                chk(FpValue::from_fp(2, 2, rm, a) == FpValue::symfpu_from_fp(2, 2, rm, a),
                    "narrowing (3,5)->(2,2) from_fp MPFR vs SymFPU");
                chk(FpValue::from_fp(2, 3, rm, a) == FpValue::symfpu_from_fp(2, 3, rm, a),
                    "narrowing (3,5)->(2,3) from_fp MPFR vs SymFPU");
            }
        }
    }

    // 1d. BV <-> FP conversions (including 1-bit BV and boundary rounding cases like 15.5 -> 16)
    {
        for (uint32_t bw : {1u, 2u, 4u, 5u}) {
            uint32_t nbv = 1u << bw;
            for (uint32_t bv = 0; bv < nbv; ++bv) {
                BigInt bi(static_cast<uint64_t>(bv));
                for (auto [eb, sb] : std::vector<std::pair<uint32_t, uint32_t>>{{2, 2}, {2, 3}, {3, 5}}) {
                    for (RoundingMode rm : kAllRMs) {
                        chk(FpValue::from_sbv(eb, sb, rm, bi, bw) ==
                            FpValue::symfpu_from_sbv(eb, sb, rm, bi, bw),
                            "from_sbv MPFR vs SymFPU");
                        chk(FpValue::from_ubv(eb, sb, rm, bi, bw) ==
                            FpValue::symfpu_from_ubv(eb, sb, rm, bi, bw),
                            "from_ubv MPFR vs SymFPU");
                    }
                }
            }
        }

        // Exhaustive fp.to_sbv / fp.to_ubv on all 256 (3,5) values into 1, 2, 4, 5-bit BVs
        for (uint32_t i = 0; i < 256; ++i) {
            FpValue a(3, 5, BigInt(static_cast<uint64_t>(i)));
            for (uint32_t bw : {1u, 2u, 4u, 5u}) {
                for (RoundingMode rm : kAllRMs) {
                    auto sbv1 = a.to_bv(rm, bw, true);
                    auto sbv2 = a.symfpu_to_bv(rm, bw, true);
                    chk(sbv1 == sbv2, "to_sbv MPFR vs SymFPU");
                    auto ubv1 = a.to_bv(rm, bw, false);
                    auto ubv2 = a.symfpu_to_bv(rm, bw, false);
                    chk(ubv1 == ubv2, "to_ubv MPFR vs SymFPU");
                }
            }
        }

        // Regression spot-check: 15.5 in (3,5) -> 5-bit unsigned BV under RNE = 16, RTZ = 15;
        // 4-bit unsigned BV under RNE = unspecified (16 overflows 4-bit unsigned [0,15]), RTZ = 15.
        FpValue v15_5 = FpValue::from_rational(3, 5, RoundingMode::RNE, Rational::value_of(31, 2));
        auto u5_rne = v15_5.to_bv(RoundingMode::RNE, 5, false);
        chk(u5_rne.has_value() && *u5_rne == BigInt(16), "15.5 -> 5-bit ubv RNE == 16");
        auto u4_rne = v15_5.to_bv(RoundingMode::RNE, 4, false);
        chk(!u4_rne.has_value(), "15.5 -> 4-bit ubv RNE overflows (unspecified)");
        auto u4_rtz = v15_5.to_bv(RoundingMode::RTZ, 4, false);
        chk(u4_rtz.has_value() && *u4_rtz == BigInt(15), "15.5 -> 4-bit ubv RTZ == 15");
    }

    // 1e. Rational -> FP conversions across exact, non-dyadic, tie, subnormal, underflow, overflow
    {
        std::vector<Rational> rats = {
            Rational::zero(),
            Rational::one(),
            Rational::mone(),
            Rational::value_of(1, 2),
            Rational::value_of(-1, 2),
            Rational::value_of(1, 3),
            Rational::value_of(-1, 3),
            Rational::value_of(1, 10),
            Rational::value_of(-1, 10),
            Rational::value_of(3, 4),
            Rational::value_of(5, 4),
            Rational::value_of(7, 4),
            Rational::value_of(15, 8),
            Rational::value_of(-15, 8),
            Rational::value_of(1, 16),
            Rational::value_of(1, 32),
            Rational::value_of(3, 32),
            Rational::value_of(-3, 32),
            Rational::value_of(100, 1),
            Rational::value_of(-100, 1),
            Rational::value_of(BigInt::pow2(1500), BigInt::one()),
            Rational::value_of(-BigInt::pow2(1500), BigInt::one()),
            Rational::value_of(BigInt::one(), BigInt::pow2(1500)),
            Rational::value_of(-BigInt::one(), BigInt::pow2(1500)),
        };
        for (const Rational& r : rats) {
            for (auto [eb, sb] : std::vector<std::pair<uint32_t, uint32_t>>{{2, 2}, {2, 3}, {3, 5}, {5, 11}, {8, 24}}) {
                for (RoundingMode rm : kAllRMs) {
                    FpValue a = FpValue::from_rational(eb, sb, rm, r);
                    FpValue b = FpValue::symfpu_from_rational(eb, sb, rm, r);
                    chk(a == b, "from_rational MPFR vs SymFPU");
                }
            }
        }
        // Tiny positive rational 1/2^1500 under RTP must round up to smallest positive subnormal (ieee=1)
        FpValue tiny_rtp = FpValue::from_rational(5, 11, RoundingMode::RTP,
                                                  Rational::value_of(BigInt::one(), BigInt::pow2(1500)));
        chk(tiny_rtp.as_ieee_bv() == BigInt::one(), "tiny positive rational under RTP -> min subnormal");
        FpValue tiny_neg_rtn = FpValue::from_rational(5, 11, RoundingMode::RTN,
                                                      Rational::value_of(-BigInt::one(), BigInt::pow2(1500)));
        chk(tiny_neg_rtn.is_subnormal() && tiny_neg_rtn.is_neg(), "tiny negative rational under RTN -> -min subnormal");
    }

    // 1f. Float32 / Float64 / Float128 representative sanity cross-check
    {
        for (auto [eb, sb] : std::vector<std::pair<uint32_t, uint32_t>>{{8, 24}, {11, 53}, {15, 113}}) {
            FpValue a = FpValue::from_rational(eb, sb, RoundingMode::RNE, Rational::value_of(1, 3));
            FpValue b = FpValue::from_rational(eb, sb, RoundingMode::RNE, Rational::value_of(-7, 5));
            FpValue c = FpValue::from_rational(eb, sb, RoundingMode::RNE, Rational::value_of(11, 17));
            for (RoundingMode rm : kAllRMs) {
                chk(a.fp_add(rm, b) == a.symfpu_add(rm, b), "wide add MPFR vs SymFPU");
                chk(a.fp_mul(rm, b) == a.symfpu_mul(rm, b), "wide mul MPFR vs SymFPU");
                chk(a.fp_div(rm, b) == a.symfpu_div(rm, b), "wide div MPFR vs SymFPU");
                chk(a.fp_fma(rm, b, c) == a.symfpu_fma(rm, b, c), "wide fma MPFR vs SymFPU");
                chk(a.fp_sqrt(rm) == a.symfpu_sqrt(rm), "wide sqrt MPFR vs SymFPU");
            }
        }
    }

    std::cout << "[PASS] test_fp_value_exhaustive_mpfr_vs_symfpu\n";
}

// =========================================================================
// 2. Symbolic Word-Blasting & IEEE-754 Semantics
// =========================================================================
void test_fp_word_blasting_and_ieee_semantics() {
    // 2a. Non-associativity of FP addition (SAT with model-check)
    {
        std::string res = run_smt(
            "(set-logic QF_FP)\n"
            "(declare-const x (_ FloatingPoint 3 5))\n"
            "(declare-const y (_ FloatingPoint 3 5))\n"
            "(declare-const z (_ FloatingPoint 3 5))\n"
            "(assert (not (fp.isNaN x)))\n"
            "(assert (not (fp.isNaN y)))\n"
            "(assert (not (fp.isNaN z)))\n"
            "(assert (not (fp.eq (fp.add RNE (fp.add RNE x y) z) (fp.add RNE x (fp.add RNE y z)))))\n"
            "(check-sat)\n");
        chk(trim(res) == "sat", "FP addition non-associativity SAT");
    }

    // 2b. Commutativity of FP addition (UNSAT negation, incl. NaN & signed zeros!)
    {
        std::string res = run_smt(
            "(set-logic QF_FP)\n"
            "(declare-const rm RoundingMode)\n"
            "(declare-const x (_ FloatingPoint 3 5))\n"
            "(declare-const y (_ FloatingPoint 3 5))\n"
            "(assert (distinct (fp.add rm x y) (fp.add rm y x)))\n"
            "(check-sat)\n");
        chk(trim(res) == "unsat", "FP addition commutativity holds for all RM and NaN");
    }

    // 2c. FMA differs from mul + add (single rounding vs double rounding)
    {
        std::string res = run_smt(
            "(set-logic QF_FP)\n"
            "(declare-const x (_ FloatingPoint 3 5))\n"
            "(declare-const y (_ FloatingPoint 3 5))\n"
            "(declare-const z (_ FloatingPoint 3 5))\n"
            "(assert (not (fp.isNaN (fp.fma RNE x y z))))\n"
            "(assert (distinct (fp.fma RNE x y z) (fp.add RNE (fp.mul RNE x y) z)))\n"
            "(check-sat)\n");
        chk(trim(res) == "sat", "FMA vs mul+add differs (SAT)");
    }

    // 2d. Single SMT-LIB NaN value & signed zero equality distinction
    {
        std::string res = run_smt(
            "(set-logic QF_FP)\n"
            "(declare-const x (_ FloatingPoint 5 11))\n"
            "(push 1)\n"
            "(assert (fp.isNaN x))\n"
            "(assert (distinct x (_ NaN 5 11)))\n"
            "(check-sat)\n"
            "(pop 1)\n"
            "(push 1)\n"
            "(assert (fp.eq (_ +zero 5 11) (_ -zero 5 11)))\n"
            "(assert (distinct (_ +zero 5 11) (_ -zero 5 11)))\n"
            "(check-sat)\n"
            "(pop 1)\n"
            "(push 1)\n"
            "(assert (fp.eq (_ NaN 5 11) (_ NaN 5 11)))\n"
            "(check-sat)\n"
            "(pop 1)\n");
        chk(res == "unsat\nsat\nunsat\n", "single NaN + signed zero semantics");
    }

    // 2e. Symbolic sqrt, rem, roundToIntegral, conversions, chainable comparisons
    {
        std::string res = run_smt(
            "(set-logic QF_BVFP)\n"
            "(declare-const x (_ FloatingPoint 5 11))\n"
            "(declare-const y (_ FloatingPoint 5 11))\n"
            "(declare-const z (_ FloatingPoint 5 11))\n"
            "(assert (fp.lt x y z))\n"
            "(assert (fp.isNormal x))\n"
            "(assert (fp.isNormal z))\n"
            "(assert (fp.eq (fp.sqrt RNE (fp.mul RNE y y)) (fp.abs y)))\n"
            "(assert (not (fp.isZero (fp.rem z x))))\n"
            "(assert (= ((_ fp.to_sbv 16) RTZ (fp.roundToIntegral RTZ y)) ((_ fp.to_sbv 16) RTZ y)))\n"
            "(check-sat)\n");
        chk(trim(res) == "sat", "combined sqrt/rem/rti/to_sbv/chainable-lt SAT");
    }

    // 2f. Symbolic RM with constant Real in to_fp (5-way ITE elimination)
    {
        std::string res = run_smt(
            "(set-logic QF_FPLRA)\n"
            "(declare-const rm RoundingMode)\n"
            "(declare-const x (_ FloatingPoint 5 11))\n"
            "(assert (= x ((_ to_fp 5 11) rm (/ 1.0 3.0))))\n"
            "(assert (fp.gt x ((_ to_fp 5 11) RTZ (/ 1.0 3.0))))\n"
            "(check-sat)\n"
            "(push 1)\n"
            "(assert (or (= rm RTZ) (= rm RTN)))\n"
            "(check-sat)\n"
            "(pop 1)\n");
        chk(res == "sat\nunsat\n", "symbolic RM with constant Real in to_fp");
    }

    // 2g. 1-bit BV <-> FP conversions (signed: 0 -> +0, 1 -> -1; unsigned: 0 -> +0, 1 -> +1)
    {
        std::string res = run_smt(
            "(set-logic QF_BVFP)\n"
            "(declare-const b (_ BitVec 1))\n"
            "(declare-const x (_ FloatingPoint 3 5))\n"
            "(assert (= b #b1))\n"
            "(assert (= x ((_ to_fp 3 5) RNE b)))\n"
            "(assert (not (fp.eq x ((_ to_fp 3 5) RNE (- 1.0)))))\n"
            "(check-sat)\n");
        chk(trim(res) == "unsat", "1-bit signed BV #b1 -> -1.0");
    }

    std::cout << "[PASS] test_fp_word_blasting_and_ieee_semantics\n";
}

// =========================================================================
// 3. Partial Operators (fp.min / fp.max / fp.to_sbv / fp.to_ubv) & Congruence
// =========================================================================
void test_fp_partial_operators_and_congruence() {
    // 3a. fp.min(+0, -0) can be BOTH +0 and -0, and nothing else
    {
        std::string res = run_smt(
            "(set-logic QF_FP)\n"
            "(push 1)\n"
            "(assert (= (fp.min (_ +zero 5 11) (_ -zero 5 11)) (_ +zero 5 11)))\n"
            "(check-sat)\n"
            "(pop 1)\n"
            "(push 1)\n"
            "(assert (= (fp.min (_ +zero 5 11) (_ -zero 5 11)) (_ -zero 5 11)))\n"
            "(check-sat)\n"
            "(pop 1)\n"
            "(push 1)\n"
            "(assert (distinct (fp.min (_ +zero 5 11) (_ -zero 5 11)) (_ +zero 5 11)))\n"
            "(assert (distinct (fp.min (_ +zero 5 11) (_ -zero 5 11)) (_ -zero 5 11)))\n"
            "(check-sat)\n"
            "(pop 1)\n");
        chk(res == "sat\nsat\nunsat\n", "fp.min(+0, -0) allows +0 and -0 and nothing else");
    }

    // 3b. fp.min congruence: identical arguments must match, swapped (+0,-0) vs (-0,+0) may differ
    {
        std::string res = run_smt(
            "(set-logic QF_FP)\n"
            "(declare-const x (_ FloatingPoint 5 11))\n"
            "(declare-const y (_ FloatingPoint 5 11))\n"
            "(push 1)\n"
            "(assert (= x (_ +zero 5 11)))\n"
            "(assert (= y (_ -zero 5 11)))\n"
            "(assert (distinct (fp.min x y) (fp.min (_ +zero 5 11) (_ -zero 5 11))))\n"
            "(check-sat)\n"
            "(pop 1)\n"
            "(push 1)\n"
            "(assert (distinct (fp.min (_ +zero 5 11) (_ -zero 5 11)) (fp.min (_ -zero 5 11) (_ +zero 5 11))))\n"
            "(check-sat)\n"
            "(pop 1)\n"
            "(push 1)\n"
            "(assert (distinct (fp.max (_ +zero 5 11) (_ -zero 5 11)) (fp.max (_ -zero 5 11) (_ +zero 5 11))))\n"
            "(check-sat)\n"
            "(pop 1)\n");
        chk(res == "unsat\nsat\nsat\n", "fp.min/fp.max congruence & argument-order independence");
    }

    // 3c. fp.to_sbv / fp.to_ubv unspecified on NaN / +oo / out-of-range + congruence
    {
        std::string res = run_smt(
            "(set-logic QF_BVFP)\n"
            "(declare-const rm1 RoundingMode)\n"
            "(declare-const rm2 RoundingMode)\n"
            "(declare-const x (_ FloatingPoint 5 11))\n"
            "(declare-const y (_ FloatingPoint 5 11))\n"
            "(push 1)\n"
            "(assert (= ((_ fp.to_sbv 8) RNE (_ NaN 5 11)) #x2a))\n"
            "(check-sat)\n"
            "(pop 1)\n"
            "(push 1)\n"
            "(assert (= ((_ fp.to_ubv 8) RTZ (_ -oo 5 11)) #xff))\n"
            "(check-sat)\n"
            "(pop 1)\n"
            "(push 1)\n"
            "(assert (= rm1 rm2))\n"
            "(assert (= x y))\n"
            "(assert (fp.isNaN x))\n"
            "(assert (distinct ((_ fp.to_sbv 8) rm1 x) ((_ fp.to_sbv 8) rm2 y)))\n"
            "(check-sat)\n"
            "(pop 1)\n"
            "(push 1)\n"
            "(assert (distinct ((_ fp.to_ubv 8) RNE (_ NaN 5 11)) ((_ fp.to_ubv 8) RTZ (_ NaN 5 11))))\n"
            "(check-sat)\n"
            "(pop 1)\n");
        chk(res == "sat\nsat\nunsat\nsat\n", "fp.to_sbv/to_ubv unspecified & congruence");
    }

    // 3d. Model hygiene: internal @fp_* helper symbols must NEVER leak into get-model
    {
        std::string res = run_smt(
            "(set-logic QF_BVFP)\n"
            "(declare-const x (_ FloatingPoint 5 11))\n"
            "(declare-const b (_ BitVec 8))\n"
            "(assert (= (fp.min (_ +zero 5 11) (_ -zero 5 11)) x))\n"
            "(assert (= ((_ fp.to_ubv 8) RNE (_ NaN 5 11)) b))\n"
            "(check-sat)\n"
            "(get-model)\n");
        chk(res.find("sat\n") == 0, "partial ops model SAT");
        chk(res.find("@fp") == std::string::npos, "no internal @fp symbols leaked in get-model");
    }

    std::cout << "[PASS] test_fp_partial_operators_and_congruence\n";
}

// =========================================================================
// 4. Rewriter Rules & Cardinality Pigeonhole
// =========================================================================
void test_fp_rewriter_rules() {
    Theory th(Logics::value_of("QF_BVFP"));
    bv::BvRewriter rw(th);

    Sort* fp32 = th.get_fp_sort(8, 24);
    Sort* rm_s = th.get_rm_sort();
    Term* x = th.term(th.declare_fun("x", {}, fp32));
    Term* pz = th.fp_pos_zero(8, 24);
    Term* nz = th.fp_neg_zero(8, 24);
    Term* nan_t = th.fp_nan(8, 24);

    auto mk1 = [&](std::string_view op, Term* a) {
        Term* arr[1] = {a};
        return th.term(op, arr);
    };
    auto mk2 = [&](std::string_view op, Term* a, Term* b) {
        Term* arr[2] = {a, b};
        return th.term(op, arr);
    };

    // Double negation & abs idempotence
    Term* neg_neg_x = mk1(smtlib::FP_NEG, mk1(smtlib::FP_NEG, x));
    chk(rw.rewrite(neg_neg_x) == x, "rewrite (fp.neg (fp.neg x)) == x");

    Term* abs_x = mk1(smtlib::FP_ABS, x);
    Term* abs_abs_x = mk1(smtlib::FP_ABS, abs_x);
    chk(rw.rewrite(abs_abs_x) == abs_x, "rewrite (fp.abs (fp.abs x)) == (fp.abs x)");

    // fp.eq with NaN -> false
    Term* eq_nan = mk2(smtlib::FP_EQ, x, nan_t);
    chk(rw.rewrite(eq_nan) == th.false_term(), "rewrite (fp.eq x NaN) == false");

    // fp.min(+0, -0) MUST NOT fold to a constant (preserves partiality)
    Term* min_z = mk2(smtlib::FP_MIN, pz, nz);
    Term* rw_min_z = rw.rewrite(min_z);
    fp::FpValue dummy(2, 2, BigInt::zero());
    chk(!fp::get_fp_constant(rw_min_z, dummy), "fp.min(+0, -0) not folded to concrete constant");

    // Pigeonhole distinct on 6 RoundingMode variables -> false
    std::vector<Term*> rms;
    for (int i = 0; i < 6; ++i) {
        rms.push_back(th.term(th.declare_fun("r" + std::to_string(i), {}, rm_s)));
    }
    chk(rw.rewrite(th.mk_distinct(rms)) == th.false_term(), "distinct on 6 RMs rewrites to false");

    // 5 distinct RMs is SAT; 6 distinct RMs is UNSAT
    {
        std::string res = run_smt(
            "(set-logic QF_FP)\n"
            "(declare-const r0 RoundingMode)\n"
            "(declare-const r1 RoundingMode)\n"
            "(declare-const r2 RoundingMode)\n"
            "(declare-const r3 RoundingMode)\n"
            "(declare-const r4 RoundingMode)\n"
            "(declare-const r5 RoundingMode)\n"
            "(push 1)\n"
            "(assert (distinct r0 r1 r2 r3 r4))\n"
            "(check-sat)\n"
            "(pop 1)\n"
            "(push 1)\n"
            "(assert (distinct r0 r1 r2 r3 r4 r5))\n"
            "(check-sat)\n"
            "(pop 1)\n");
        chk(res == "sat\nunsat\n", "RoundingMode cardinality == 5");
    }

    // Small FP (2,2) has 15 distinct SMT-LIB values (16 bit patterns minus 1 duplicate NaN)
    {
        std::ostringstream ss;
        ss << "(set-logic QF_FP)\n";
        for (int i = 0; i < 16; ++i) {
            ss << "(declare-const f" << i << " (_ FloatingPoint 2 2))\n";
        }
        ss << "(push 1)\n(assert (distinct";
        for (int i = 0; i < 15; ++i) ss << " f" << i;
        ss << "))\n(check-sat)\n(pop 1)\n";
        ss << "(push 1)\n(assert (distinct";
        for (int i = 0; i < 16; ++i) ss << " f" << i;
        ss << "))\n(check-sat)\n(pop 1)\n";
        chk(run_smt(ss.str()) == "sat\nunsat\n", "(_ FloatingPoint 2 2) cardinality == 15");
    }

    std::cout << "[PASS] test_fp_rewriter_rules\n";
}

// =========================================================================
// 5. Logics, Incremental, Arrays (finite extensionality), UF, Quantifiers
// =========================================================================
void test_fp_logics_incremental_arrays_uf_quant() {
    // 5a. Finite-domain Array extensionality over RoundingMode (size 5)
    {
        std::string res = run_smt(
            "(set-logic QF_AFP)\n"
            "(declare-const a (Array RoundingMode Bool))\n"
            "(assert (= (select a RNE) true))\n"
            "(assert (= (select a RNA) true))\n"
            "(assert (= (select a RTP) true))\n"
            "(assert (= (select a RTN) true))\n"
            "(push 1)\n"
            "(assert (distinct a ((as const (Array RoundingMode Bool)) true)))\n"
            "(check-sat)\n"
            "(pop 1)\n"
            "(push 1)\n"
            "(assert (= (select a RTZ) true))\n"
            "(assert (distinct a ((as const (Array RoundingMode Bool)) true)))\n"
            "(check-sat)\n"
            "(pop 1)\n");
        chk(res == "sat\nunsat\n", "Array over RoundingMode extensionality (4 vs 5 elements)");
    }

    // 5b. Combined QF_AUFBVFP with UF + Array + BV + FP + get-value + model-check
    {
        std::string res = run_smt(
            "(set-logic QF_AUFBVFP)\n"
            "(declare-fun f ((_ FloatingPoint 5 11)) (_ BitVec 16))\n"
            "(declare-const arr (Array (_ BitVec 16) (_ FloatingPoint 5 11)))\n"
            "(declare-const x (_ FloatingPoint 5 11))\n"
            "(declare-const y (_ FloatingPoint 5 11))\n"
            "(assert (fp.isNormal x))\n"
            "(assert (= y (select (store arr (f x) (fp.neg x)) (f x))))\n"
            "(assert (fp.eq (fp.add RNE x y) (_ +zero 5 11)))\n"
            "(check-sat)\n"
            "(push 1)\n"
            "(assert (not (fp.eq (fp.abs x) (fp.abs y))))\n"
            "(check-sat)\n"
            "(pop 1)\n");
        chk(res == "sat\nunsat\n", "QF_AUFBVFP combined UF+Array+BV+FP");
    }

    // 5c. Incremental push/pop, check-sat-assuming, unsat-core, unsat-assumptions
    {
        std::string res = run_smt(
            "(set-option :produce-unsat-cores true)\n"
            "(set-option :produce-unsat-assumptions true)\n"
            "(set-logic QF_FP)\n"
            "(declare-const x (_ FloatingPoint 5 11))\n"
            "(declare-const a1 Bool)\n"
            "(declare-const a2 Bool)\n"
            "(assert (! (fp.gt x (_ +zero 5 11)) :named p_pos))\n"
            "(assert (! (fp.isNegative x) :named p_neg))\n"
            "(assert (! (not (fp.isNaN x)) :named p_notnan))\n"
            "(check-sat)\n"
            "(get-unsat-core)\n",
            false);
        chk(res.find("unsat\n") == 0, "FP unsat core check-sat UNSAT");
        chk(res.find("p_pos") != std::string::npos && res.find("p_neg") != std::string::npos,
            "FP unsat core contains p_pos and p_neg");
    }
    {
        std::string res = run_smt(
            "(set-option :produce-unsat-assumptions true)\n"
            "(set-logic QF_FP)\n"
            "(declare-const x (_ FloatingPoint 5 11))\n"
            "(declare-const a Bool)\n"
            "(declare-const b Bool)\n"
            "(assert (=> a (fp.isZero x)))\n"
            "(assert (=> b (fp.isInfinite x)))\n"
            "(check-sat-assuming (a b))\n"
            "(get-unsat-assumptions)\n"
            "(check-sat-assuming (a (not b)))\n",
            false);
        chk(res.find("unsat\n") == 0 && res.find("\nsat\n") != std::string::npos,
            "FP check-sat-assuming UNSAT then SAT");
    }

    // 5d. Quantified FP: finite-domain RM + tiny FP (2,2) + MBQI on Float16
    {
        std::string res = run_smt(
            "(set-logic FP)\n"
            "(declare-const x (_ FloatingPoint 2 2))\n"
            "(assert (forall ((r RoundingMode)) (fp.eq (fp.add r x (_ +zero 2 2)) x)))\n"
            "(check-sat)\n"
            "(push 1)\n"
            "(assert (fp.isNaN x))\n"
            "(check-sat)\n"
            "(pop 1)\n");
        chk(res == "sat\nunsat\n", "Quantified FP over RoundingMode");
    }
    {
        std::string res = run_smt(
            "(set-logic BVFP)\n"
            "(assert (forall ((x (_ FloatingPoint 5 11))) (or (fp.isNaN x) (fp.eq x x))))\n"
            "(check-sat)\n"
            "(push 1)\n"
            "(assert (forall ((x (_ FloatingPoint 5 11))) (fp.eq x x)))\n"
            "(check-sat)\n"
            "(pop 1)\n");
        chk(res == "sat\nunsat\n", "Quantified Float16 MBQI SAT and UNSAT");
    }

    // 5e. Logic ALL with FP & empty-assertion FP script
    {
        std::string res = run_smt(
            "(set-logic ALL)\n"
            "(declare-const x Float32)\n"
            "(assert (fp.eq (fp.add RNE x ((_ to_fp 8 24) RNE 1.5)) ((_ to_fp 8 24) RNE 4.0)))\n"
            "(check-sat)\n");
        chk(trim(res) == "sat", "ALL logic with Float32");
    }
    {
        std::string res = run_smt(
            "(set-logic QF_FP)\n"
            "(declare-const x Float16)\n"
            "(check-sat)\n"
            "(get-model)\n");
        chk(res.find("sat\n") == 0 && res.find("define-fun x") != std::string::npos,
            "empty assertion QF_FP produces valid model");
    }

    std::cout << "[PASS] test_fp_logics_incremental_arrays_uf_quant\n";
}

// =========================================================================
// 6. Soundness Guards & Error Handling
// =========================================================================
void test_fp_soundness_guards() {
    // 6a. fp.to_real with symbolic Real MUST return unknown (never unsound sat/unsat)
    {
        std::string res = run_smt(
            "(set-logic QF_FPLRA)\n"
            "(declare-const x Float32)\n"
            "(declare-const r Real)\n"
            "(assert (= (fp.to_real x) r))\n"
            "(assert (> r 1.0))\n"
            "(check-sat)\n",
            false);
        chk(trim(res) == "unknown", "fp.to_real + symbolic Real returns unknown");
    }

    // 6b. Symbolic Real inside to_fp MUST return unknown
    {
        std::string res = run_smt(
            "(set-logic QF_FPLRA)\n"
            "(declare-const r Real)\n"
            "(assert (fp.isZero ((_ to_fp 8 24) RNE r)))\n"
            "(check-sat)\n",
            false);
        chk(trim(res) == "unknown", "symbolic Real in to_fp returns unknown");
    }

    // 6c. Mixed FP + Int arithmetic MUST return unknown (never silently drop FP!)
    {
        std::string res = run_smt(
            "(set-logic ALL)\n"
            "(declare-const x Float32)\n"
            "(declare-const i Int)\n"
            "(assert (and (fp.isZero x) (fp.isInfinite x) (> i 0)))\n"
            "(check-sat)\n",
            false);
        chk(trim(res) == "unknown" || trim(res) == "unsat",
            "mixed FP + Int must never return unsound sat");
    }
    {
        std::string res = run_smt(
            "(set-logic ALL)\n"
            "(declare-const x Float32)\n"
            "(declare-const i Int)\n"
            "(assert (and (fp.isZero x) (> i 0)))\n"
            "(check-sat)\n",
            false);
        chk(trim(res) == "unknown", "mixed FP + Int satisfiable falls back cleanly to unknown");
    }

    // 6d. FP + :produce-proofs true must not crash or lie
    {
        std::string res = run_smt(
            "(set-option :produce-proofs true)\n"
            "(set-logic QF_FP)\n"
            "(declare-const x Float16)\n"
            "(assert (and (fp.isZero x) (fp.isInfinite x)))\n"
            "(check-sat)\n",
            false);
        chk(trim(res) == "unknown", "FP with :produce-proofs true returns unknown cleanly");
    }

    // 6e. Invalid FP sorts / logics rejected cleanly by parser/theory
    for (const std::string& bad : {
             std::string("(set-logic QF_FP)(declare-const x (_ FloatingPoint 1 5))"),
             std::string("(set-logic QF_FP)(declare-const x (_ FloatingPoint 5 1))"),
             std::string("(set-logic QF_BVFP)(declare-const b (_ BitVec 8))(assert (fp.isZero ((_ to_fp 5 11) b)))"),
             std::string("(set-logic QF_LIA)(declare-const x Float32)"),
         }) {
        chk_s(smt_rejects(bad), "invalid FP input should be rejected: " + bad);
    }

    std::cout << "[PASS] test_fp_soundness_guards\n";
}

// =========================================================================
// 7. Regressions for edge cases: Array+FP refine_model, large-eb to_rational,
//    ALL-logic ModelBuilder, quantified finite-OOB to_sbv/to_ubv, eb>=59 fallback
// =========================================================================
void test_fp_edge_case_regressions() {
    using fp::FpValue;
    using fp::RoundingMode;

    // 7a. Array + FP extensionality fresh diff witness during refine_model()
    {
        std::string res = run_smt(
            "(set-logic QF_AFP)\n"
            "(declare-const a (Array (_ FloatingPoint 2 2) Bool))\n"
            "(declare-const b (Array (_ FloatingPoint 2 2) Bool))\n"
            "(assert (= (select a (fp #b0 #b00 #b0)) (select b (fp #b0 #b00 #b0))))\n"
            "(assert (distinct a b))\n"
            "(check-sat)\n");
        chk(trim(res) == "sat", "Array+FP fresh diff witness SAT without precondition failure");
    }
    // Full 15-element extensionality over (_ FloatingPoint 2 2) -> UNSAT
    {
        std::ostringstream ss;
        ss << "(set-logic QF_AFP)\n"
           << "(declare-const a (Array (_ FloatingPoint 2 2) Bool))\n"
           << "(declare-const b (Array (_ FloatingPoint 2 2) Bool))\n";
        for (uint32_t k = 0; k < 15; ++k) {
            uint32_t s = (k >> 3) & 1u, e = (k >> 1) & 3u, m = k & 1u;
            ss << "(assert (= (select a (fp #b" << s
               << " #b" << ((e >> 1) & 1u) << (e & 1u)
               << " #b" << m << ")) (select b (fp #b" << s
               << " #b" << ((e >> 1) & 1u) << (e & 1u)
               << " #b" << m << "))))\n";
        }
        ss << "(assert (distinct a b))\n(check-sat)\n";
        chk(trim(run_smt(ss.str())) == "unsat", "full 15-element FP(2,2) array extensionality UNSAT");
    }

    // 7b. Large-exponent FpValue::to_rational() & (simplify (fp.to_real ...)) must not SIGFPE/OOM
    {
        BigInt huge_exp = BigInt::pow2(40) - BigInt(2);
        FpValue big = FpValue::from_components(false, 40, huge_exp, 1, BigInt::zero());
        chk(!big.to_rational().has_value(), "huge-exponent to_rational returns nullopt safely");
        std::string res = run_smt(
            "(set-logic QF_FPLRA)\n"
            "(simplify (fp.to_real (fp #b0 #b1111111111111111111111111111111111111110 #b0)))\n",
            false);
        chk(res.find("fp.to_real") != std::string::npos, "simplify huge fp.to_real does not crash");
    }

    // 7c. ModelBuilder under ALL logic with unused declared Float32 / RoundingMode
    {
        std::string res = run_smt(
            "(set-logic ALL)\n"
            "(set-option :produce-models true)\n"
            "(declare-const a Int)\n"
            "(declare-const x Float32)\n"
            "(declare-const r RoundingMode)\n"
            "(assert (> a 5))\n"
            "(check-sat)\n"
            "(get-model)\n"
            "(get-value (x r))\n");
        chk(res.find("sat\n") == 0, "ALL logic Int + unused FP/RM SAT");
        chk(res.find("(as @") == std::string::npos, "no abstract @0 values for FP/RM in ModelBuilder");
        chk(res.find("(fp #b0") != std::string::npos && res.find("RNE") != std::string::npos,
            "ModelBuilder emits valid concrete FP and RM values");
    }

    // 7d. Quantified FP with finite out-of-range fp.to_sbv & fp.to_ubv (no spurious MBQI CE!)
    {
        std::string res = run_smt(
            "(set-logic BVFP)\n"
            "(assert (forall ((x Float32)) (=> (fp.gt x ((_ to_fp 8 24) RNE 1000.0)) (= ((_ fp.to_sbv 8) RNE x) (_ bv0 8)))))\n"
            "(check-sat)\n");
        chk(trim(res) == "sat", "quantified finite-OOB fp.to_sbv SAT");
    }
    {
        std::string res = run_smt(
            "(set-logic BVFP)\n"
            "(assert (forall ((x Float32)) (=> (fp.lt x ((_ to_fp 8 24) RNE (- 10.0))) (= ((_ fp.to_ubv 8) RNE x) (_ bv0 8)))))\n"
            "(check-sat)\n");
        chk(trim(res) == "sat", "quantified finite-OOB fp.to_ubv SAT");
    }

    // 7e. Dynamic SymFPU fallback for eb >= 59 inside MPFR-enabled build + from_rational_pow2
    {
        FpValue a = FpValue::from_rational(60, 5, RoundingMode::RNE, Rational::value_of(3, 2));
        FpValue b = FpValue::from_rational(60, 5, RoundingMode::RNE, Rational::value_of(9, 4));
        FpValue sum = a.fp_add(RoundingMode::RNE, b);
        FpValue exp_sum = FpValue::from_rational(60, 5, RoundingMode::RNE, Rational::value_of(15, 4));
        chk(sum == exp_sum, "eb=60 dynamic SymFPU concrete addition");

        FpValue p2 = FpValue::from_rational_pow2(58, 24, RoundingMode::RNE, Rational::one(), 2000000);
        chk(p2.is_normal() && p2.is_pos(), "from_rational_pow2(58,24, 1 * 2^2000000) is normal");
        FpValue p2_ovf = FpValue::from_rational_pow2(8, 24, RoundingMode::RNE, Rational::one(), 2000000);
        chk(p2_ovf.is_inf() && p2_ovf.is_pos(), "from_rational_pow2(8,24, 1 * 2^2000000) overflows to +oo");
        FpValue p2_und = FpValue::from_rational_pow2(8, 24, RoundingMode::RNE, Rational::one(), INT64_MIN);
        chk(p2_und.is_zero() && p2_und.is_pos(), "from_rational_pow2 INT64_MIN underflows cleanly");

        std::string res = run_smt(
            "(set-logic QF_FP)\n"
            "(declare-const x (_ FloatingPoint 60 5))\n"
            "(declare-const y (_ FloatingPoint 60 5))\n"
            "(assert (= x ((_ to_fp 60 5) RNE 1.5)))\n"
            "(assert (= y ((_ to_fp 60 5) RNE 2.25)))\n"
            "(assert (fp.eq (fp.add RNE x y) ((_ to_fp 60 5) RNE 3.75)))\n"
            "(check-sat)\n");
        chk(trim(res) == "sat", "eb=60 symbolic solve SAT");
    }

    // 7f. Exact subnormal RNA vs RNE half-ULP tie-breaking in Float16
    {
        std::string res = run_smt(
            "(set-logic QF_FP)\n"
            "(declare-const x Float16)\n"
            "(declare-const y Float16)\n"
            "(assert (= x (fp #b0 #b00000 #b0000000101)))\n"
            "(assert (= y ((_ to_fp 5 11) RNE 0.5)))\n"
            "(assert (or\n"
            "  (distinct (fp.mul RNA x y) (fp #b0 #b00000 #b0000000011))\n"
            "  (distinct (fp.mul RNE x y) (fp #b0 #b00000 #b0000000010))\n"
            "  (distinct (fp.mul RNA (fp #b0 #b00000 #b0000000101) ((_ to_fp 5 11) RNE 0.5)) (fp #b0 #b00000 #b0000000011))\n"
            "  (distinct (fp.mul RNE (fp #b0 #b00000 #b0000000101) ((_ to_fp 5 11) RNE 0.5)) (fp #b0 #b00000 #b0000000010))\n"
            "))\n"
            "(check-sat)\n");
        chk(trim(res) == "unsat", "Float16 subnormal RNA vs RNE tie-breaking");
    }

    std::cout << "[PASS] test_fp_edge_case_regressions\n";
}

// =========================================================================
// 8. OMT / MaxSMT with FP, ModelBuilder FP evaluation, let/define-fun to_fp
// =========================================================================
void test_fp_omt_model_eval_and_let_define_fun() {
    // 8a. OMT with FP+BV under --check-models (and explicit FP constants, RM, define-fun)
    {
        std::string res = run_smt(
            "(set-logic QF_BVFP)\n"
            "(declare-const b (_ BitVec 8))\n"
            "(assert (fp.lt ((_ to_fp_unsigned 5 11) RNE b) ((_ to_fp 5 11) RNE 10.0)))\n"
            "(maximize b)\n"
            "(check-sat)\n"
            "(get-objectives)\n");
        chk(res.find("sat\n") == 0 && res.find("(b 9)") != std::string::npos,
            "OMT QF_BVFP maximize b == 9 with model-check");
    }
    {
        std::string res = run_smt(
            "(set-logic QF_BVFP)\n"
            "(define-fun hi () Float16 (fp #b0 #b10010 #b0100000000))\n"
            "(declare-const b (_ BitVec 8))\n"
            "(declare-const rm RoundingMode)\n"
            "(declare-const z Float16)\n"
            "(assert (= rm RNE))\n"
            "(assert (distinct rm RTZ))\n"
            "(assert (= z (_ +zero 5 11)))\n"
            "(assert (distinct z (_ -zero 5 11)))\n"
            "(assert (fp.lt ((_ to_fp_unsigned 5 11) rm b) hi))\n"
            "(maximize b)\n"
            "(check-sat)\n"
            "(get-objectives)\n");
        chk(res.find("sat\n") == 0 && res.find("(b 9)") != std::string::npos,
            "OMT QF_BVFP with explicit FP literal, define-fun, RM eq/distinct");
    }

    // 8b. MaxSMT with FP soft constraints across all engines (maxres, rc2, linear)
    for (const char* eng : {"maxres", "rc2", "linear"}) {
        std::ostringstream ss;
        ss << "(set-option :opt.maxsat_engine " << eng << ")\n"
           << "(set-logic QF_BVFP)\n"
           << "(declare-const x Float16)\n"
           << "(declare-const y Float16)\n"
           << "(assert (fp.isNormal x))\n"
           << "(assert (fp.isNormal y))\n"
           << "(assert-soft (fp.lt x y) :weight 3 :id c)\n"
           << "(assert-soft (fp.gt x y) :weight 5 :id c)\n"
           << "(check-sat)\n"
           << "(get-objectives)\n";
        std::string res = run_smt(ss.str());
        chk_s(res.find("sat\n") == 0 && res.find("(c 3)") != std::string::npos,
              std::string("FP MaxSMT engine ") + eng + " expected sat & (c 3), got: " + res);
    }

    // MaxSMT with maxlex disabled, rational weights, lexicographic MaxSMT + BV maximize, Pareto, and ALL+Bool hard
    {
        std::string res = run_smt(
            "(set-option :opt.maxlex_enable false)\n"
            "(set-option :opt.maxsat_engine rc2)\n"
            "(set-logic QF_BVFP)\n"
            "(declare-const x Float16)\n"
            "(declare-const y Float16)\n"
            "(assert (fp.isNormal x))\n"
            "(assert (fp.isNormal y))\n"
            "(assert-soft (fp.lt x y) :weight 3 :id c)\n"
            "(assert-soft (fp.gt x y) :weight 5 :id c)\n"
            "(assert-soft (fp.eq x y) :weight 4 :id c)\n"
            "(check-sat)\n"
            "(get-objectives)\n");
        chk(res.find("sat\n") == 0 && res.find("(c 7)") != std::string::npos,
            "FP MaxSMT rc2 maxlex=false 3-way conflict cost == 7");
    }
    {
        std::string res = run_smt(
            "(set-option :opt.maxsat_engine linear)\n"
            "(set-logic QF_BVFP)\n"
            "(declare-const x Float16)\n"
            "(declare-const y Float16)\n"
            "(assert (fp.isNormal x))\n"
            "(assert (fp.isNormal y))\n"
            "(assert-soft (fp.lt x y) :weight 1.5 :id c)\n"
            "(assert-soft (fp.gt x y) :weight 2.5 :id c)\n"
            "(assert-soft (fp.eq x y) :weight 0.5 :id c)\n"
            "(check-sat)\n"
            "(get-objectives)\n");
        chk(res.find("sat\n") == 0 && res.find("(c 2)") != std::string::npos,
            "FP MaxSMT linear rational weights cost == 2");
    }
    {
        std::string res = run_smt(
            "(set-logic QF_BVFP)\n"
            "(declare-const b (_ BitVec 4))\n"
            "(declare-const x Float16)\n"
            "(assert (= x ((_ to_fp_unsigned 5 11) RNE b)))\n"
            "(assert-soft (fp.lt x ((_ to_fp 5 11) RNE 5.0)) :weight 2 :id c)\n"
            "(assert-soft (fp.gt x ((_ to_fp 5 11) RNE 10.0)) :weight 1 :id c)\n"
            "(maximize b)\n"
            "(check-sat)\n"
            "(get-objectives)\n");
        chk(res.find("sat\n") == 0 && res.find("(c 1)") != std::string::npos && res.find("(b 4)") != std::string::npos,
            "Lexicographic FP MaxSMT + BV maximize");
    }
    {
        std::string res = run_smt(
            "(set-option :opt.priority pareto)\n"
            "(set-logic QF_BVFP)\n"
            "(declare-const b (_ BitVec 3))\n"
            "(declare-const x Float16)\n"
            "(assert (= x ((_ to_fp_unsigned 5 11) RNE b)))\n"
            "(assert-soft (fp.leq x ((_ to_fp 5 11) RNE 3.0)) :weight 1 :id c)\n"
            "(maximize b)\n"
            "(check-sat)\n"
            "(get-objectives)\n"
            "(check-sat)\n"
            "(get-objectives)\n"
            "(check-sat)\n");
        chk(res.find("(c 0)") != std::string::npos && res.find("(b 3)") != std::string::npos &&
            res.find("(c 1)") != std::string::npos && res.find("(b 7)") != std::string::npos &&
            res.find("unsat\n") != std::string::npos,
            "Pareto FP MaxSMT + BV maximize enumerates both Pareto points");
    }
    {
        std::string res = run_smt(
            "(set-logic ALL)\n"
            "(declare-const p Bool)\n"
            "(declare-const x Float16)\n"
            "(declare-const y Float16)\n"
            "(assert p)\n"
            "(assert-soft (fp.lt x y) :weight 3 :id c)\n"
            "(assert-soft (fp.gt x y) :weight 5 :id c)\n"
            "(check-sat)\n"
            "(get-objectives)\n");
        chk(res.find("sat\n") == 0 && res.find("(c 3)") != std::string::npos,
            "ALL logic Bool hard + FP soft MaxSMT");
    }

    // 8c. ModelBuilder::evaluate() on FP operators under ALL logic (bv_model_active_ == false)
    {
        std::string res = run_smt(
            "(set-logic ALL)\n"
            "(set-option :produce-models true)\n"
            "(assert true)\n"
            "(check-sat)\n"
            "(get-value (\n"
            "  (fp.eq (fp.add RNE ((_ to_fp 5 11) RNE 1.5) ((_ to_fp 5 11) RNE 2.5)) ((_ to_fp 5 11) RNE 4.0))\n"
            "  (fp.lt ((_ to_fp 5 11) RNE 1.5) ((_ to_fp 5 11) RNE 2.5))\n"
            "  (fp.gt ((_ to_fp 5 11) RNE 1.5) ((_ to_fp 5 11) RNE 2.5))\n"
            "  (fp.eq (fp.add RTZ (fp #b0 #b01111 #b0000000000) (fp #b0 #b00100 #b0000000000)) (fp #b0 #b01111 #b0000000000))\n"
            "  (fp.gt (fp.add RTP (fp #b0 #b01111 #b0000000000) (fp #b0 #b00100 #b0000000000)) (fp #b0 #b01111 #b0000000000))\n"
            "  (fp.eq (fp.fma RNE ((_ to_fp 5 11) RNE 2.0) ((_ to_fp 5 11) RNE 3.0) ((_ to_fp 5 11) RNE 1.0)) ((_ to_fp 5 11) RNE 7.0))\n"
            "  (fp.eq (fp.sqrt RNE ((_ to_fp 5 11) RNE 9.0)) ((_ to_fp 5 11) RNE 3.0))\n"
            "  (fp.eq (fp.roundToIntegral RTP ((_ to_fp 5 11) RNE 2.25)) ((_ to_fp 5 11) RNE 3.0))\n"
            "  (= ((_ fp.to_ubv 8) RTZ ((_ to_fp 5 11) RNE 7.5)) (_ bv7 8))\n"
            "  (= ((_ fp.to_sbv 8) RTZ ((_ to_fp 5 11) RNE (- 7.5))) (_ bv249 8))\n"
            "  (= (fp.to_real ((_ to_fp 5 11) RNE 2.5)) (/ 5.0 2.0))\n"
            "  (= RNE roundNearestTiesToEven)\n"
            "  (= RNE RTZ)\n"
            "  (= (_ +zero 5 11) (_ -zero 5 11))\n"
            "  (fp.eq (_ +zero 5 11) (_ -zero 5 11))\n"
            "))\n");
        chk(res.find("sat\n") == 0, "ALL logic ModelBuilder FP get-value SAT");
        std::istringstream iss(res);
        std::string line;
        std::getline(iss, line); // "sat"
        const bool expected[15] = {
            true, true, false, true, true, true, true, true,
            true, true, true, true, false, false, true
        };
        for (int i = 0; i < 15; ++i) {
            chk_s(static_cast<bool>(std::getline(iss, line)), "missing get-value line " + std::to_string(i));
            std::string suffix = expected[i] ? (i == 14 ? " true))" : " true)") : (i == 14 ? " false))" : " false)");
            chk_s(line.size() >= suffix.size() && line.compare(line.size() - suffix.size(), suffix.size(), suffix) == 0,
                  "ModelBuilder FP get-value line " + std::to_string(i) + " mismatch: " + line);
        }
    }
    {
        // Direct ModelBuilder::evaluate verification via HelixSolver::get_value
        HelixSolver s;
        s.set_option(":produce-models", true);
        s.set_logic("ALL");
        s.assert_term(s.theory().true_term());
        chk(s.check_sat() == LBool::SAT, "ALL true SAT");
        Theory& th = s.theory();
        Term* rne = th.rm_const(fp::RoundingMode::RNE);
        Term* rtz = th.rm_const(fp::RoundingMode::RTZ);
        Term* rtp = th.rm_const(fp::RoundingMode::RTP);
        Term* a = fp::mk_fp_constant(th, fp::FpValue::from_rational(5, 11, fp::RoundingMode::RNE, Rational::value_of(3, 2)));
        Term* b = fp::mk_fp_constant(th, fp::FpValue::from_rational(5, 11, fp::RoundingMode::RNE, Rational::value_of(5, 2)));
        Term* four = fp::mk_fp_constant(th, fp::FpValue::from_rational(5, 11, fp::RoundingMode::RNE, Rational::value_of(4, 1)));
        Term* one = fp::mk_fp_constant(th, fp::FpValue::from_rational(5, 11, fp::RoundingMode::RNE, Rational::one()));
        Term* tiny = fp::mk_fp_constant(th, fp::FpValue::from_rational_pow2(5, 11, fp::RoundingMode::RNE, Rational::one(), -11));
        Term* add_args[3] = {rne, a, b};
        Term* add_t = th.term(smtlib::FP_ADD, add_args);
        Term* lt_args[2] = {a, b};
        Term* lt_t = th.term(smtlib::FP_LT, lt_args);
        Term* rtz_args[3] = {rtz, one, tiny};
        Term* rtz_add = th.term(smtlib::FP_ADD, rtz_args);
        Term* rtp_args[3] = {rtp, one, tiny};
        Term* rtp_add = th.term(smtlib::FP_ADD, rtp_args);
        Term* queries[4] = {add_t, lt_t, rtz_add, rtp_add};
        auto vals = s.get_value(queries);
        chk(vals[0].value == four, "ModelBuilder fp.add(1.5, 2.5) == 4.0");
        chk(vals[1].value == th.true_term(), "ModelBuilder fp.lt(1.5, 2.5) == true");
        chk(vals[2].value == one, "ModelBuilder fp.add(RTZ, 1.0, 2^-11) == 1.0");
        chk(vals[3].value != one, "ModelBuilder fp.add(RTP, 1.0, 2^-11) > 1.0");
    }

    // 8d. let-bound and define-fun constant Real expressions inside ((_ to_fp eb sb) rm r)
    {
        std::string res = run_smt(
            "(set-logic QF_FPLRA)\n"
            "(define-fun c () Real 1.5)\n"
            "(declare-const x Float16)\n"
            "(assert (= x ((_ to_fp 5 11) RNE c)))\n"
            "(assert (fp.eq x ((_ to_fp 5 11) RNE 1.5)))\n"
            "(check-sat)\n");
        chk(trim(res) == "sat", "define-fun Real constant in to_fp -> sat");
    }
    {
        std::string res = run_smt(
            "(set-logic QF_FPLRA)\n"
            "(declare-const x Float16)\n"
            "(assert (let ((c 1.5)) (= x ((_ to_fp 5 11) RNE c))))\n"
            "(assert (fp.eq x ((_ to_fp 5 11) RNE 1.5)))\n"
            "(check-sat)\n");
        chk(trim(res) == "sat", "let-bound Real constant in to_fp -> sat");
    }
    {
        std::string res = run_smt(
            "(set-logic QF_FPLRA)\n"
            "(define-fun half ((a Real)) Real (/ a 2.0))\n"
            "(define-fun to16 ((r Real)) Float16 ((_ to_fp 5 11) RNE r))\n"
            "(declare-const x Float16)\n"
            "(declare-const y Float16)\n"
            "(declare-const z Float16)\n"
            "(assert (= x (to16 (half 3.0))))\n"
            "(assert (let ((a 1.0)) (let ((a 2.0) (b (+ a 0.5))) (= y ((_ to_fp 5 11) RNE b)))))\n"
            "(assert (= z ((_ to_fp 5 11) RNE (let ((c 1.5)) c))))\n"
            "(assert (and (fp.eq x y) (fp.eq y z) (fp.eq z ((_ to_fp 5 11) RNE 1.5))))\n"
            "(check-sat)\n"
            "(push 1)\n"
            "(assert (not (fp.eq y ((_ to_fp 5 11) RNE 1.5))))\n"
            "(check-sat)\n"
            "(pop 1)\n");
        chk(res == "sat\nunsat\n", "parameterized define-fun + parallel shadowing let + inner let in to_fp");
    }
    {
        std::string res = run_smt(
            "(set-logic ALL)\n"
            "(assert (forall ((rm RoundingMode)) (let ((c 1.5)) (fp.eq ((_ to_fp 5 11) rm c) ((_ to_fp 5 11) RNE 1.5)))))\n"
            "(check-sat)\n");
        chk(trim(res) == "sat", "quantified FP with let-bound Real constant -> sat");
    }
    // Negative soundness guards for symbolic Real via let / define-fun -> MUST stay unknown
    for (const std::string& script : {
             std::string("(set-logic QF_FPLRA)(declare-const r Real)(declare-const x Float16)"
                         "(assert (let ((c r)) (= x ((_ to_fp 5 11) RNE c))))(check-sat)\n"),
             std::string("(set-logic QF_FPLRA)(define-fun to16 ((a Real)) Float16 ((_ to_fp 5 11) RNE a))"
                         "(declare-const r Real)(declare-const x Float16)"
                         "(assert (= x (to16 r)))(check-sat)\n"),
             std::string("(set-logic QF_FPLRA)(declare-const r Real)(declare-const x Float16)"
                         "(assert (let ((c 1.5)) (and (= x ((_ to_fp 5 11) RNE c)) (> r c))))(check-sat)\n"),
         }) {
        chk_s(trim(run_smt(script, false)) == "unknown",
              "symbolic Real via let/define-fun must stay unknown: " + script);
    }

    // 8e. OMT partial FP ops (--check-models & get-value), QF_FP Pareto, DT with FP/RM fields,
    //     and generalized const Real/Bool/FP expressions in let/define-fun to_fp
    {
        std::string res = run_smt(
            "(set-logic QF_BVFP)\n"
            "(declare-const b (_ BitVec 8))\n"
            "(assert (= (fp.min (_ +zero 5 11) (_ -zero 5 11)) (_ +zero 5 11)))\n"
            "(assert (= (fp.max (_ +zero 5 11) (_ -zero 5 11)) (_ -zero 5 11)))\n"
            "(assert (= ((_ fp.to_ubv 8) RNE (_ NaN 5 11)) #x05))\n"
            "(assert (= ((_ fp.to_sbv 8) RNE ((_ to_fp 5 11) RNE 1000.0)) #x2a))\n"
            "(assert (bvult b #x05))\n"
            "(maximize b)\n"
            "(check-sat)\n"
            "(get-value (b (fp.min (_ +zero 5 11) (_ -zero 5 11))\n"
            "              (fp.max (_ +zero 5 11) (_ -zero 5 11))\n"
            "              ((_ fp.to_ubv 8) RNE (_ NaN 5 11))\n"
            "              ((_ fp.to_sbv 8) RNE ((_ to_fp 5 11) RNE 1000.0))))\n");
        chk(res.find("sat\n") == 0 && res.find("(_ bv4 8)") != std::string::npos &&
            res.find("(_ bv5 8)") != std::string::npos && res.find("(_ bv42 8)") != std::string::npos,
            "OMT partial FP ops (min/max +0/-0, OOB/NaN to_ubv/to_sbv) pass --check-models & get-value");
    }
    {
        std::string res = run_smt(
            "(set-option :opt.priority pareto)\n"
            "(set-logic QF_FP)\n"
            "(declare-const x Float16)\n"
            "(declare-const y Float16)\n"
            "(assert (fp.isNormal x))\n"
            "(assert (fp.isNormal y))\n"
            "(assert-soft (fp.lt x y) :weight 3 :id c1)\n"
            "(assert-soft (fp.gt x y) :weight 5 :id c2)\n"
            "(check-sat)\n(get-objectives)\n"
            "(check-sat)\n(get-objectives)\n"
            "(check-sat)\n");
        chk(res.find("(c1 0)") != std::string::npos && res.find("(c2 5)") != std::string::npos &&
            res.find("(c1 3)") != std::string::npos && res.find("(c2 0)") != std::string::npos &&
            res.find("unsat\n") != std::string::npos,
            "QF_FP Pareto MaxSMT without BV logic declaration");
    }
    {
        std::string res = run_smt(
            "(set-logic ALL)\n"
            "(set-option :produce-models true)\n"
            "(declare-datatype Box ((box (v Float16))))\n"
            "(declare-datatype RBox ((rbox (r RoundingMode))))\n"
            "(declare-const a Box)\n"
            "(declare-const b Box)\n"
            "(declare-const ra RBox)\n"
            "(declare-const rb RBox)\n"
            "(assert (distinct a b))\n"
            "(assert (distinct ra rb))\n"
            "(check-sat)\n"
            "(get-model)\n");
        chk(res.find("sat\n") == 0 && res.find("(as @") == std::string::npos,
            "ModelBuilder datatype distinct values with FP/RM fields emit concrete FP/RM literals");
    }
    {
        std::string res = run_smt(
            "(set-logic QF_FPLRA)\n"
            "(define-fun choose ((b Bool) (u Real) (v Real)) Real (ite b u v))\n"
            "(declare-const x Float16)\n"
            "(declare-const y Float16)\n"
            "(declare-const z Float16)\n"
            "(declare-const w Float16)\n"
            "(assert (= x ((_ to_fp 5 11) RNE (choose true 1.5 2.5))))\n"
            "(assert (let ((b true)) (let ((c (ite b 1.5 2.5))) (= y ((_ to_fp 5 11) RNE c)))))\n"
            "(assert (let ((c (fp.to_real (fp.add RNE ((_ to_fp 5 11) RNE 1.0) ((_ to_fp 5 11) RNE 0.5))))) (= z ((_ to_fp 5 11) RNE c))))\n"
            "(assert (= w ((_ to_fp 5 11) RNE (ite (< 1.0 2.0) 1.5 2.5))))\n"
            "(assert (and (fp.eq x y) (fp.eq y z) (fp.eq z w) (fp.eq w ((_ to_fp 5 11) RNE 1.5))))\n"
            "(check-sat)\n");
        chk(trim(res) == "sat",
            "define-fun Bool+Real ite, let Bool+ite, let fp.to_real(const fp.add), and arith-cond ite in to_fp");
    }

    // 8f. Deep shared let-DAG expansion, lexical shadowing, FP comm canonicalization, and 2-stage divider
    {
        // 35-level shared let DAG (tree size ~4^35) with array store/select + to_fp + fp.lt + ite:
        // verifies iterative memoized expand_let_env finishes in milliseconds for both UNSAT & SAT.
        std::ostringstream ss;
        ss << "(set-logic QF_ABVFP)\n"
           << "(declare-const arr (Array (_ BitVec 32) (_ BitVec 8)))\n"
           << "(assert\n"
           << "  (let ((a0 (store (store (store (store arr (_ bv0 32) (_ bv0 8)) (_ bv1 32) (_ bv0 8)) (_ bv2 32) (_ bv128 8)) (_ bv3 32) (_ bv63 8))))\n"
           << "  (let ((x0 (_ bv0 32)))\n";
        for (int i = 1; i <= 35; ++i) {
            ss << "  (let ((x" << i << " (ite (fp.lt ((_ to_fp 8 24) (concat (select a0 (bvadd x" << (i - 1)
               << " (_ bv3 32))) (concat (select a0 (bvadd x" << (i - 1) << " (_ bv2 32)))"
               << " (concat (select a0 (bvadd x" << (i - 1) << " (_ bv1 32))) (select a0 x" << (i - 1) << ")))))"
               << " ((_ to_fp 8 24) (_ bv1073741824 32))) (_ bv" << (i % 5) << " 32) x" << (i - 1) << ")))\n";
        }
        ss << "  (bvult x35 (_ bv10 32))";
        for (int i = 0; i <= 36; ++i) ss << ")";
        ss << ")\n(check-sat)\n";
        chk(trim(run_smt(ss.str())) == "sat", "35-level shared let DAG QF_ABVFP SAT with --check-models");

        std::string unsat_script = ss.str();
        auto pos = unsat_script.find("(bvult x35 (_ bv10 32))");
        unsat_script.replace(pos, std::string("(bvult x35 (_ bv10 32))").size(), "(not (bvult x35 (_ bv10 32)))");
        chk(trim(run_smt(unsat_script)) == "unsat", "35-level shared let DAG QF_ABVFP UNSAT");
    }
    {
        // Lexical shadowing across nested let scopes for FP & BV terms
        std::string res = run_smt(
            "(set-logic QF_ABVFP)\n"
            "(declare-const x Float16)\n"
            "(assert (let ((a ((_ to_fp 5 11) RNE 1.5)))\n"
            "          (let ((b a))\n"
            "            (let ((a ((_ to_fp 5 11) RNE 9.5)))\n"
            "              (and (= x b) (fp.eq b ((_ to_fp 5 11) RNE 1.5)) (fp.eq a ((_ to_fp 5 11) RNE 9.5)))))))\n"
            "(check-sat)\n"
            "(push 1)\n"
            "(assert (not (fp.eq x ((_ to_fp 5 11) RNE 1.5))))\n"
            "(check-sat)\n"
            "(pop 1)\n");
        chk(res == "sat\nunsat\n", "nested let lexical shadowing in QF_ABVFP");
    }
    {
        // Commutative canonicalization of fp.add / fp.mul / fp.fma (and non-commutativity of fp.min/max on +/-0)
        std::string res = run_smt(
            "(set-logic QF_FP)\n"
            "(declare-const a Float16)\n"
            "(declare-const b Float16)\n"
            "(declare-const c Float16)\n"
            "(declare-const rm RoundingMode)\n"
            "(assert (or\n"
            "  (distinct (fp.add rm a b) (fp.add rm b a))\n"
            "  (distinct (fp.mul rm a b) (fp.mul rm b a))\n"
            "  (distinct (fp.fma rm a b c) (fp.fma rm b a c))))\n"
            "(check-sat)\n");
        chk(trim(res) == "unsat", "fp.add/fp.mul/fp.fma strict SMT-LIB commutativity");

        std::string minmax_noncomm = run_smt(
            "(set-logic QF_FP)\n"
            "(assert (distinct (fp.min (_ +zero 5 11) (_ -zero 5 11)) (fp.min (_ -zero 5 11) (_ +zero 5 11))))\n"
            "(check-sat)\n");
        chk(trim(minmax_noncomm) == "sat", "fp.min(+0,-0) vs fp.min(-0,+0) must remain independent");
    }
    {
        // Float32 chained fp.div (exercises eager 2-stage 52-bit divider + shared udiv/urem cache)
        std::string res = run_smt(
            "(set-logic QF_FP)\n"
            "(declare-const a Float32)\n"
            "(declare-const b Float32)\n"
            "(declare-const c Float32)\n"
            "(assert (fp.gt a ((_ to_fp 8 24) RNE 1.0)))\n"
            "(assert (fp.lt a ((_ to_fp 8 24) RNE 10.0)))\n"
            "(assert (fp.gt b ((_ to_fp 8 24) RNE 1.0)))\n"
            "(assert (fp.lt b ((_ to_fp 8 24) RNE 4.0)))\n"
            "(assert (= c (fp.div RNE (fp.div RNE a b) b)))\n"
            "(assert (fp.gt c ((_ to_fp 8 24) RNE 0.5)))\n"
            "(assert (fp.lt c ((_ to_fp 8 24) RNE 2.0)))\n"
            "(check-sat)\n");
        chk(trim(res) == "sat", "Float32 chained fp.div SAT with --check-models");
    }

    // 8g. Statically-eliminable lambdas across QF_ABV, QF_ABVFP, incremental push/pop,
    //     assumptions, unsat cores, store/ite/curried lambdas, let-shadowing, and quantified ABV/ABVFP
    {
        // Direct select(lambda), select(store(lambda)), select(ite(c, lam1, lam2)), curried 2D lambda
        std::string res = run_smt(
            "(set-logic QF_ABVFP)\n"
            "(declare-const k (_ BitVec 8))\n"
            "(declare-const i (_ BitVec 8))\n"
            "(declare-const c Bool)\n"
            "(declare-const v Float16)\n"
            "(declare-const r1 Float16)\n"
            "(declare-const r2 Float16)\n"
            "(declare-const r3 (_ BitVec 8))\n"
            "(assert (= v ((_ to_fp 5 11) RNE 3.5)))\n"
            "(assert (= r1 (select (store (lambda ((x (_ BitVec 8))) ((_ to_fp_unsigned 5 11) RNE x)) k v) i)))\n"
            "(assert (= r2 (select (ite c (lambda ((x (_ BitVec 8))) ((_ to_fp_unsigned 5 11) RNE x))\n"
            "                             (lambda ((x (_ BitVec 8))) (fp.neg ((_ to_fp_unsigned 5 11) RNE x)))) i)))\n"
            "(assert (= r3 (select (select (lambda ((a (_ BitVec 8))) (lambda ((b (_ BitVec 8))) (bvadd a b))) k) i)))\n"
            "(assert (= i #x04))\n"
            "(assert (= k #x04))\n"
            "(assert (not c))\n"
            "(assert (fp.eq r1 ((_ to_fp 5 11) RNE 3.5)))\n"
            "(assert (fp.eq r2 ((_ to_fp 5 11) RNE (- 4.0))))\n"
            "(assert (= r3 #x08))\n"
            "(check-sat)\n"
            "(push 1)\n"
            "(assert (not (fp.eq r1 ((_ to_fp 5 11) RNE 3.5))))\n"
            "(check-sat)\n"
            "(pop 1)\n"
            "(push 1)\n"
            // Incremental top-level lambda alias + store chain + check-sat-assuming
            "(declare-const a (Array (_ BitVec 8) Float16))\n"
            "(declare-const b (Array (_ BitVec 8) Float16))\n"
            "(declare-const z Float16)\n"
            "(assert (= a (lambda ((x (_ BitVec 8))) (fp.add RNE ((_ to_fp_unsigned 5 11) RNE x) v))))\n"
            "(assert (= b (store a #x01 ((_ to_fp 5 11) RNE 9.0))))\n"
            "(assert (= z (select b #x02)))\n"
            "(assert (fp.eq z ((_ to_fp 5 11) RNE 5.5)))\n"
            "(check-sat)\n"
            "(check-sat-assuming ((fp.eq (select b #x01) ((_ to_fp 5 11) RNE 9.0))))\n"
            "(check-sat-assuming ((not (fp.eq (select b #x01) ((_ to_fp 5 11) RNE 9.0)))))\n"
            "(pop 1)\n");
        chk_s(res == "sat\nunsat\nsat\nsat\nunsat\n",
              "QF_ABVFP static lambda (store/ite/curried/incremental/assuming), got: " + res);
    }
    {
        // let-shadowing & capture-avoidance inside lambda + unsat-core tracking
        std::string res = run_smt(
            "(set-option :produce-unsat-cores true)\n"
            "(set-logic QF_ABV)\n"
            "(declare-const i (_ BitVec 8))\n"
            "(assert (! (= i #x03) :named a_i))\n"
            "(assert (! (= (let ((x #x07)) (select (lambda ((x (_ BitVec 8))) (bvadd x #x01)) i)) #x04) :named a_shad))\n"
            "(assert (! (= (let ((y #x07)) (select (lambda ((x (_ BitVec 8))) (bvadd x y)) i)) #x0a) :named a_cap))\n"
            "(assert (! (= (select (store (lambda ((x (_ BitVec 8))) (bvadd x #x01)) #x05 #x20) i) #x99) :named a_bad))\n"
            "(check-sat)\n"
            "(get-unsat-core)\n");
        chk_s(res.find("unsat\n") == 0 && res.find("a_i") != std::string::npos &&
              res.find("a_bad") != std::string::npos,
              "QF_ABV lambda let-shadowing + unsat core, got: " + res);
    }
    {
        // Quantified ABVFP with statically-eliminable lambda & top-level lambda alias
        std::string res = run_smt(
            "(set-logic ABVFP)\n"
            "(declare-const a (Array (_ BitVec 4) Float16))\n"
            "(assert (= a (lambda ((x (_ BitVec 4))) ((_ to_fp_unsigned 5 11) RNE x))))\n"
            "(assert (forall ((x (_ BitVec 4))) (fp.geq (select a x) ((_ to_fp 5 11) RNE 0.0))))\n"
            "(check-sat)\n"
            "(push 1)\n"
            "(assert (exists ((x (_ BitVec 4))) (fp.lt (select a x) ((_ to_fp 5 11) RNE 0.0))))\n"
            "(check-sat)\n"
            "(pop 1)\n");
        chk_s(res == "sat\nunsat\n", "ABVFP quantified static lambda alias, got: " + res);
    }
    {
        // Soundness guards: inequivalent FP lambda equality refuted by concrete probing,
        // non-eliminable FP lambda equality agreeing on probes MUST return unknown (not unsound sat),
        // cyclic lambda alias MUST NOT infinite loop, and cross-level incremental alias MUST be sound!
        std::string ne_fp = run_smt(
            "(set-logic QF_ABVFP)\n"
            "(assert (= (lambda ((x (_ BitVec 8))) ((_ to_fp 5 11) RNE 1.0))\n"
            "           (lambda ((x (_ BitVec 8))) ((_ to_fp 5 11) RNE 2.0))))\n"
            "(check-sat)\n", false);
        chk_s(trim(ne_fp) == "unsat", "distinct constant FP lambda eq must be unsat, got: " + ne_fp);

        std::string ne_fp_guard = run_smt(
            "(set-logic QF_ABVFP)\n"
            "(assert (= (lambda ((x (_ BitVec 8))) (ite (= x #x55) ((_ to_fp 5 11) RNE 1.0) ((_ to_fp 5 11) RNE 2.0)))\n"
            "           (lambda ((x (_ BitVec 8))) ((_ to_fp 5 11) RNE 2.0))))\n"
            "(check-sat)\n", false);
        chk_s(trim(ne_fp_guard) == "unknown" || trim(ne_fp_guard) == "unsat",
              "non-eliminable FP lambda eq agreeing on probes must not return sat, got: " + ne_fp_guard);

        std::string cyc = run_smt(
            "(set-logic QF_ABVFP)\n"
            "(declare-const a (Array (_ BitVec 8) Float16))\n"
            "(assert (= a (lambda ((x (_ BitVec 8))) (select a x))))\n"
            "(check-sat)\n", false);
        chk_s(trim(cyc) == "unknown", "cyclic FP lambda alias must terminate and return unknown, got: " + cyc);

        std::string xlevel = run_smt(
            "(set-logic QF_ABV)\n"
            "(declare-const a (Array (_ BitVec 8) (_ BitVec 8)))\n"
            "(assert (= (select a #x00) #x05))\n"
            "(check-sat)\n"
            "(push 1)\n"
            "(assert (= a (lambda ((x (_ BitVec 8))) x)))\n"
            "(check-sat)\n"
            "(pop 1)\n");
        chk_s(xlevel == "sat\nunsat\n", "cross-level incremental lambda alias must be unsat, got: " + xlevel);
    }

    // 8h. BvArraySolver Read-over-Lambda, distinct extensionality, and positive-eq soundness guard
    {
        // Disjunctive Read-over-Lambda (non-statically-eliminable): UNSAT & SAT with --check-models
        std::string rol_unsat = run_smt(
            "(set-logic QF_ABV)\n"
            "(declare-const p Bool)\n"
            "(declare-const k (_ BitVec 8))\n"
            "(declare-const a (Array (_ BitVec 8) (_ BitVec 8)))\n"
            "(assert (or p (= a (lambda ((i (_ BitVec 8))) (bvadd i #x01)))))\n"
            "(assert (not p))\n"
            "(assert (= k #x05))\n"
            "(assert (= (select a k) #x00))\n"
            "(check-sat)\n");
        chk_s(trim(rol_unsat) == "unsat", "Read-over-Lambda disjunctive UNSAT, got: " + rol_unsat);

        // Disjunction of two different lambdas: probing refutes simultaneous equality -> clean SAT
        std::string rol_disj_sat = run_smt(
            "(set-logic QF_ABV)\n"
            "(declare-const a (Array (_ BitVec 8) (_ BitVec 8)))\n"
            "(assert (or (= a (lambda ((i (_ BitVec 8))) (bvadd i #x01)))\n"
            "            (= a (lambda ((i (_ BitVec 8))) (bvadd i #x02)))))\n"
            "(assert (= (select a #x03) #x05))\n"
            "(check-sat)\n");
        chk_s(trim(rol_disj_sat) == "sat", "Read-over-Lambda disjunction of two lambdas SAT, got: " + rol_disj_sat);

        std::string rol_sat = run_smt(
            "(set-logic QF_ABVFP)\n"
            "(declare-const p Bool)\n"
            "(declare-const k (_ BitVec 8))\n"
            "(declare-const a (Array (_ BitVec 8) Float16))\n"
            "(assert (or p (= a (lambda ((i (_ BitVec 8))) ((_ to_fp_unsigned 5 11) RNE i)))))\n"
            "(assert (not p))\n"
            "(assert (= k #x03))\n"
            "(assert (fp.eq (select (store a #x02 ((_ to_fp 5 11) RNE 9.0)) k) ((_ to_fp 5 11) RNE 3.0)))\n"
            "(check-sat)\n"
            "(push 1)\n"
            "(assert (not (fp.eq (select a #x03) ((_ to_fp 5 11) RNE 3.0))))\n"
            "(check-sat)\n"
            "(pop 1)\n");
        chk_s(rol_sat == "sat\nunsat\n", "Read-over-Lambda FP SAT+UNSAT with --check-models, got: " + rol_sat);

        // Negative-equality (`distinct`) extensionality over lambdas & store-over-lambda
        std::string dist_tests = run_smt(
            "(set-logic QF_ABV)\n"
            "(push 1)\n"
            "(assert (distinct (lambda ((i (_ BitVec 8))) (bvadd i #x01))\n"
            "                  (lambda ((i (_ BitVec 8))) (bvadd #x01 i))))\n"
            "(check-sat)\n"
            "(pop 1)\n"
            "(push 1)\n"
            "(assert (distinct (lambda ((i (_ BitVec 8))) i)\n"
            "                  (lambda ((i (_ BitVec 8))) (bvadd i #x01))))\n"
            "(check-sat)\n"
            "(pop 1)\n"
            "(push 1)\n"
            "(assert (distinct (store (lambda ((i (_ BitVec 8))) i) #x05 #x05)\n"
            "                  (lambda ((i (_ BitVec 8))) i)))\n"
            "(check-sat)\n"
            "(pop 1)\n"
            "(push 1)\n"
            "(assert (distinct (store (lambda ((i (_ BitVec 8))) i) #x05 #x06)\n"
            "                  (lambda ((i (_ BitVec 8))) i)))\n"
            "(check-sat)\n"
            "(pop 1)\n");
        chk_s(dist_tests == "unsat\nsat\nunsat\nsat\n",
              "BvArraySolver distinct extensionality over lambdas, got: " + dist_tests);

        // Positive-equality between two distinct FP lambdas: probing refutes 1.0 == 2.0 -> unsat;
        // lambdas agreeing at probe points (#x00, #x01) but differing at #x55 MUST stay unknown!
        std::string pos_refute = run_smt(
            "(set-logic QF_ABVFP)\n"
            "(declare-const a (Array (_ BitVec 8) Float16))\n"
            "(assert (= a (lambda ((i (_ BitVec 8))) ((_ to_fp 5 11) RNE 1.0))))\n"
            "(assert (= a (lambda ((i (_ BitVec 8))) ((_ to_fp 5 11) RNE 2.0))))\n"
            "(check-sat)\n", false);
        chk_s(trim(pos_refute) == "unsat", "positive eq between 1.0 and 2.0 FP lambdas must be unsat, got: " + pos_refute);

        std::string pos_guard = run_smt(
            "(set-logic QF_ABVFP)\n"
            "(declare-const a (Array (_ BitVec 8) Float16))\n"
            "(assert (= a (lambda ((i (_ BitVec 8))) (ite (= i #x55) ((_ to_fp 5 11) RNE 1.0) ((_ to_fp 5 11) RNE 2.0)))))\n"
            "(assert (= a (lambda ((i (_ BitVec 8))) ((_ to_fp 5 11) RNE 2.0))))\n"
            "(check-sat)\n", false);
        chk_s(trim(pos_guard) == "unknown" || trim(pos_guard) == "unsat",
              "positive eq between distinct FP lambdas agreeing on probes must not return sat, got: " + pos_guard);

        // Cyclic unsatisfiable BV lambda fixed-point `a = lambda i. select(a, i) + 1` MUST NOT return sat!
        std::string cyc_bv = run_smt(
            "(set-logic ABV)\n"
            "(declare-const a (Array (_ BitVec 8) (_ BitVec 8)))\n"
            "(assert (= a (lambda ((i (_ BitVec 8))) (bvadd (select a i) #x01))))\n"
            "(check-sat)\n", false);
        chk_s(trim(cyc_bv) == "unsat" || trim(cyc_bv) == "unknown",
              "cyclic unsatisfiable BV lambda must not return sat, got: " + cyc_bv);
    }

    // 8i. BvQuantSolver NaN-aware to_fp/(fp ...) DER + alternating quantifiers + partial FP ops in MBQI
    {
        // NaN-aware soundness: x = NaN must satisfy `(exists v. (= x (fp ... v)) and exp(v) == all1 and sig(v) != 0)`
        std::string nan_der = run_smt(
            "(set-logic BVFP)\n"
            "(declare-const x Float16)\n"
            "(assert (forall ((v (_ BitVec 16)))\n"
            "          (or (not (= x (fp ((_ extract 15 15) v) ((_ extract 14 10) v) ((_ extract 9 0) v))))\n"
            "              (not (and (= ((_ extract 14 10) v) #b11111) (distinct ((_ extract 9 0) v) #b0000000000))))))\n"
            "(check-sat)\n"
            "(push 1)\n"
            "(assert (fp.isNaN x))\n"
            "(check-sat)\n"
            "(pop 1)\n"
            "(push 1)\n"
            "(assert (= x ((_ to_fp 5 11) RNE 2.5)))\n"
            "(check-sat)\n"
            "(pop 1)\n");
        chk_s(nan_der == "sat\nunsat\nsat\n",
              "BVFP NaN-aware (fp ...) DER soundness, got: " + nan_der);

        // Alternating forall/exists with (fp ...) bijection (mirrors SV-COMP BVFP benchmarks)
        std::string alt_bvfp = run_smt(
            "(set-logic BVFP)\n"
            "(declare-const x Float32)\n"
            "(declare-const y Float32)\n"
            "(assert (not (exists ((v (_ BitVec 32)))\n"
            "               (and (= x (fp ((_ extract 31 31) v) ((_ extract 30 23) v) ((_ extract 22 0) v)))\n"
            "                    (bvugt (bvand v #x7fffffff) #x7f800000)))))\n"
            "(assert (forall ((w (_ BitVec 32)))\n"
            "          (or (not (= y (fp ((_ extract 31 31) w) ((_ extract 30 23) w) ((_ extract 22 0) w))))\n"
            "              (exists ((u (_ BitVec 32))) (= (bvadd u #x00000001) w)))))\n"
            "(check-sat)\n");
        chk_s(trim(alt_bvfp) == "sat", "BVFP alternating quantifiers with (fp ...), got: " + alt_bvfp);
    }

    // 8j. Float32/Float64 wide mul/div 2-tier lazy BV abstraction + eager-probe fallback + push/pop
    {
        // Incremental push/pop with Float32 chained fp.mul & fp.div (exercises lazy path on level >= 1)
        std::string inc_mul_div = run_smt(
            "(set-logic QF_FP)\n"
            "(declare-const a Float32)\n"
            "(declare-const b Float32)\n"
            "(declare-const c Float32)\n"
            "(assert (fp.gt a ((_ to_fp 8 24) RNE 1.5)))\n"
            "(assert (fp.lt a ((_ to_fp 8 24) RNE 4.0)))\n"
            "(assert (fp.gt b ((_ to_fp 8 24) RNE 2.0)))\n"
            "(assert (fp.lt b ((_ to_fp 8 24) RNE 5.0)))\n"
            "(check-sat)\n"
            "(push 1)\n"
            "(assert (= c (fp.div RNE (fp.mul RNE a b) b)))\n"
            "(assert (fp.gt c ((_ to_fp 8 24) RNE 1.0)))\n"
            "(assert (fp.lt c ((_ to_fp 8 24) RNE 5.0)))\n"
            "(check-sat)\n"
            "(pop 1)\n"
            "(push 1)\n"
            "(assert (= c (fp.mul RNE a b)))\n"
            "(assert (fp.lt c ((_ to_fp 8 24) RNE 2.5)))\n"
            "(check-sat)\n"
            "(pop 1)\n"
            "(push 1)\n"
            "(assert (fp.gt (fp.mul RNE a b) ((_ to_fp 8 24) RNE 3.0)))\n"
            "(check-sat)\n"
            "(pop 1)\n");
        chk_s(inc_mul_div == "sat\nsat\nunsat\nsat\n",
              "incremental push/pop with lazy Float32 mul/div, got: " + inc_mul_div);

        // Single-query Float32 UNSAT chain with many fp.mul/fp.div (exercises eager probe -> lazy CEGAR fallback)
        std::string unsat_chain = run_smt(
            "(set-logic QF_FP)\n"
            "(declare-const x Float32)\n"
            "(declare-const y Float32)\n"
            "(assert (fp.geq x ((_ to_fp 8 24) RNE 2.0)))\n"
            "(assert (fp.leq x ((_ to_fp 8 24) RNE 3.0)))\n"
            "(assert (fp.geq y ((_ to_fp 8 24) RNE 2.0)))\n"
            "(assert (fp.leq y ((_ to_fp 8 24) RNE 3.0)))\n"
            "(assert (fp.lt (fp.mul RNE (fp.mul RNE x y) (fp.div RNE x y)) ((_ to_fp 8 24) RNE 3.5)))\n"
            "(check-sat)\n");
        chk_s(trim(unsat_chain) == "unsat",
              "Float32 mul/div UNSAT chain, got: " + unsat_chain);
    }

    std::cout << "[PASS] test_fp_omt_model_eval_and_let_define_fun\n";
}

}  // namespace

int run_fp_tests() {
    test_fp_value_exhaustive_mpfr_vs_symfpu();
    test_fp_word_blasting_and_ieee_semantics();
    test_fp_partial_operators_and_congruence();
    test_fp_rewriter_rules();
    test_fp_logics_incremental_arrays_uf_quant();
    test_fp_soundness_guards();
    test_fp_edge_case_regressions();
    test_fp_omt_model_eval_and_let_define_fun();
    std::cout << "All fp tests passed!\n";
    return 0;
}
