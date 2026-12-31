#include "logic/bigint.hpp"
#include "logic/logics.hpp"
#include "logic/rational.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/theory.hpp"
#include "smtlib2/helix_solver.hpp"
#include "theory/bv/bv_rewriter.hpp"
#include "theory/fp/fp_rewriter.hpp"
#include "theory/fp/fp_value.hpp"
#include "theory/fp/rounding_mode.hpp"

#include <cstdlib>
#include <iostream>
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
// 2. Rewriter Rules & Cardinality Pigeonhole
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

    std::cout << "[PASS] test_fp_rewriter_rules\n";
}

// =========================================================================
// 3. Edge-case C++ API checks: large-eb to_rational, eb>=59 SymFPU fallback
// =========================================================================
void test_fp_edge_case_regressions() {
    using fp::FpValue;
    using fp::RoundingMode;

    // Large-exponent FpValue::to_rational() must return nullopt safely (no SIGFPE/OOM)
    {
        BigInt huge_exp = BigInt::pow2(40) - BigInt(2);
        FpValue big = FpValue::from_components(false, 40, huge_exp, 1, BigInt::zero());
        chk(!big.to_rational().has_value(), "huge-exponent to_rational returns nullopt safely");
    }

    // Dynamic SymFPU fallback for eb >= 59 inside MPFR-enabled build + from_rational_pow2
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
    }

    std::cout << "[PASS] test_fp_edge_case_regressions\n";
}

// =========================================================================
// 4. Direct ModelBuilder::evaluate FP verification via HelixSolver::get_value
// =========================================================================
void test_fp_model_eval_api() {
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

    std::cout << "[PASS] test_fp_model_eval_api\n";
}
}  // namespace

int run_fp_tests() {
    test_fp_value_exhaustive_mpfr_vs_symfpu();
    test_fp_rewriter_rules();
    test_fp_edge_case_regressions();
    test_fp_model_eval_api();
    std::cout << "All fp tests passed!\n";
    return 0;
}
