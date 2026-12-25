"""Comprehensive tests for IEEE-754 Floating-Point support in the Helix Python API."""

from fractions import Fraction
import math
import unittest

import helix as hx


class TestFloatingPointPythonAPI(unittest.TestCase):
    def test_sorts_and_rounding_modes(self):
        c = hx.Context()
        rm_s = hx.FPRMSort(c)
        self.assertTrue(hx.is_fprm_sort(rm_s))
        self.assertEqual(rm_s.kind(), hx.HELIX_ROUNDING_MODE_SORT)
        self.assertEqual(str(rm_s), "RoundingMode")

        s16 = hx.Float16(c)
        s32 = hx.Float32(c)
        s64 = hx.Float64(c)
        s128 = hx.Float128(c)
        sc = hx.FPSort(3, 5, c)
        self.assertTrue(hx.is_fp_sort(s16))
        self.assertEqual((s16.ebits(), s16.sbits()), (5, 11))
        self.assertEqual((s32.ebits(), s32.sbits()), (8, 24))
        self.assertEqual((s64.ebits(), s64.sbits()), (11, 53))
        self.assertEqual((s128.ebits(), s128.sbits()), (15, 113))
        self.assertEqual((sc.ebits(), sc.sbits()), (3, 5))
        self.assertEqual(str(s32), "FPSort(8, 24)")

        with self.assertRaises(hx.HelixException):
            hx.FPSort(1, 5, c)
        with self.assertRaises(hx.HelixException):
            hx.FPSort(5, 1, c)

        rms = [hx.RNE(c), hx.RNA(c), hx.RTP(c), hx.RTN(c), hx.RTZ(c)]
        for r in rms:
            self.assertTrue(hx.is_fprm(r))
            self.assertTrue(hx.is_fprm_value(r))
        rm_sym = hx.FPRM("rm", c)
        self.assertTrue(hx.is_fprm(rm_sym))
        self.assertFalse(hx.is_fprm_value(rm_sym))

    def test_numerals_and_inspection(self):
        c = hx.Context()
        s32 = hx.Float32(c)

        nan = hx.fpNaN(s32)
        pinf = hx.fpPlusInfinity(s32)
        ninf = hx.fpMinusInfinity(s32)
        pz = hx.fpPlusZero(s32)
        nz = hx.fpMinusZero(s32)

        self.assertTrue(hx.is_fp_value(nan) and nan.isNaN())
        self.assertFalse(nan.isPositive() or nan.isNegative())
        with self.assertRaises(hx.HelixException):
            nan.sign()

        self.assertTrue(pinf.isInf() and pinf.isPositive() and not pinf.sign())
        self.assertTrue(ninf.isInf() and ninf.isNegative() and ninf.sign())
        self.assertTrue(pz.isZero() and pz.isPositive() and not pz.sign())
        self.assertTrue(nz.isZero() and nz.isNegative() and nz.sign())

        # Negative zero via float(-0.0)
        nz_f = hx.FPVal(-0.0, s32)
        self.assertTrue(nz_f.isZero() and nz_f.isNegative())
        self.assertEqual(math.copysign(1.0, nz_f.as_double()), -1.0)

        # Normal number 2.5 in Float32: sign=0, biased exp=128, unbiased exp=1, sig=2^21, ieee=0x40200000
        v = hx.FPVal(2.5, s32)
        self.assertTrue(v.isNormal() and v.isPositive() and not v.sign())
        self.assertEqual(v.sign_as_bv().as_long(), 0)
        self.assertEqual(v.exponent_as_long(biased=False), 1)
        self.assertEqual(v.exponent_as_long(biased=True), 128)
        self.assertEqual(v.exponent_as_bv(biased=True).as_long(), 128)
        self.assertEqual(v.significand_as_long(), 1 << 21)
        self.assertEqual(v.significand_as_bv().as_long(), 1 << 21)
        self.assertEqual(v.as_ieee_bv().as_long(), 0x40200000)
        self.assertEqual(v.as_double(), 2.5)
        self.assertEqual(v.py_value(), 2.5)

        # Binary exponent form FPVal(sig, exp, sort) and Fraction form
        v_bin = hx.FPVal(5, -1, s32)
        self.assertEqual(v_bin.as_ieee_bv().as_long(), 0x40200000)
        v_frac = hx.FPVal(Fraction(5, 2), s32)
        self.assertEqual(v_frac.as_ieee_bv().as_long(), 0x40200000)

        # fpFP constructor on concrete BVs folds cleanly to numeral
        constructed = hx.fpFP(hx.BitVecVal(1, 1, c), hx.BitVecVal(128, 8, c), hx.BitVecVal(1 << 21, 23, c))
        self.assertTrue(hx.is_fp_value(constructed))
        self.assertEqual(constructed.as_double(), -2.5)

        # Subnormal, zero, NaN, Inf exponent inspection & wide-exponent format numeral
        sub = hx.FPVal(1, -149, s32)
        self.assertTrue(sub.isSubnormal())
        self.assertEqual(sub.exponent_as_long(biased=True), 0)
        self.assertEqual(sub.exponent_as_long(biased=False), -126)
        self.assertEqual(pz.exponent_as_long(biased=False), 0)
        with self.assertRaises(hx.HelixException):
            nan.exponent_as_long(biased=False)
        with self.assertRaises(hx.HelixException):
            pinf.exponent_as_long(biased=False)

        s58 = hx.FPSort(58, 24, c)
        big58 = hx.FPVal("1p2000000", s58)
        self.assertTrue(big58.isNormal() and big58.isPositive())
        tiny32 = hx.FPVal("1p-9223372036854775808", s32)
        self.assertTrue(tiny32.isZero() and tiny32.isPositive())

    def test_arithmetic_operators_and_solving(self):
        c = hx.Context()
        s16 = hx.Float16(c)
        x, y = hx.FPs("x y", s16, c)

        s = hx.SolverFor("QF_BVFP", c)
        s.add(hx.fpIsNormal(x))
        s.add(hx.fpEQ(x + 1.5, 4.0))
        s.add(y == -x)
        s.add(hx.fpEQ(abs(y), x))
        s.add(x < 3.0)
        s.add(x >= 2.0)
        self.assertEqual(s.check(), hx.sat)

        m = s.model()
        xv = m.eval(x, model_completion=True)
        yv = m.eval(y, model_completion=True)
        self.assertTrue(isinstance(xv, hx.FPNumRef))
        self.assertEqual(xv.as_double(), 2.5)
        self.assertEqual(yv.as_double(), -2.5)

        # FMA, sqrt, rem, roundToIntegral, conversions
        s.push()
        s.add(hx.fpEQ(hx.fpFMA(hx.RNE(c), x, hx.FPVal(2.0, s16), hx.FPVal(1.0, s16)), hx.FPVal(6.0, s16)))
        s.add(hx.fpToSBV(hx.RTZ(c), x, 8) == hx.BitVecVal(2, 8, c))
        s.add(hx.fpToUBV(hx.RNE(c), x, hx.BitVecSort(8, c)) == hx.BitVecVal(2, 8, c))
        s.add(hx.fpEQ(hx.fpSqrt(hx.RNE(c), hx.FPVal(4.0, s16)), hx.FPVal(2.0, s16)))
        s.add(hx.fpEQ(hx.fpRoundToIntegral(hx.RTP(c), x), hx.FPVal(3.0, s16)))
        self.assertEqual(s.check(), hx.sat)
        s.pop()

        # Conversions: BV->FP (IEEE, signed, unsigned), FP->FP, Real->FP
        s2 = hx.SolverFor("QF_BVFP", c)
        bv16 = hx.BitVec("bv16", 16, c)
        f32 = hx.FP("f32", hx.Float32(c), c)
        s2.add(hx.fpBVToFP(bv16, s16) == hx.FPVal(2.5, s16))
        s2.add(f32 == hx.fpToFP(hx.RNE(c), hx.fpBVToFP(bv16, s16), hx.Float32(c)))
        s2.add(hx.fpEQ(hx.fpToFPUnsigned(hx.RNE(c), hx.BitVecVal(5, 8, c), s16), hx.FPVal(5.0, s16)))
        s2.add(hx.fpEQ(hx.fpToFP(hx.RNE(c), hx.BitVecVal(-5, 8, c), s16), hx.FPVal(-5.0, s16)))
        self.assertEqual(s2.check(), hx.sat)
        m2 = s2.model()
        self.assertEqual(m2.eval(f32, True).as_double(), 2.5)

    def test_partial_ops_arrays_quantifiers_and_translate(self):
        c = hx.Context()
        s16 = hx.Float16(c)
        pz = hx.fpPlusZero(s16)
        nz = hx.fpMinusZero(s16)

        # Partial fp.min(+0, -0) can be either +0 or -0
        for target in (pz, nz):
            s = hx.SolverFor("QF_FP", c)
            s.add(hx.fpMin(pz, nz) == target)
            self.assertEqual(s.check(), hx.sat)

        # Finite-domain Array over RoundingMode
        s_arr = hx.SolverFor("QF_AFP", c)
        arr = hx.Array("a", hx.FPRMSort(c), hx.BoolSort(c))
        for r in (hx.RNE(c), hx.RNA(c), hx.RTP(c), hx.RTN(c), hx.RTZ(c)):
            s_arr.add(hx.Select(arr, r) == True)
        s_arr.add(arr != hx.K(hx.FPRMSort(c), True))
        self.assertEqual(s_arr.check(), hx.unsat)

        # Quantifier over RoundingMode
        s_q = hx.SolverFor("FP", c)
        rm = hx.FPRM("rm", c)
        x = hx.FP("x", hx.FPSort(2, 2, c), c)
        s_q.add(hx.ForAll([rm], hx.fpEQ(hx.fpAdd(rm, x, hx.fpPlusZero(hx.FPSort(2, 2, c))), x)))
        self.assertEqual(s_q.check(), hx.sat)

        # Cross-context translate
        c2 = hx.Context()
        expr = hx.fpAdd(hx.RNE(c), hx.FP("z", s16, c), hx.FPVal(1.5, s16))
        tr = expr.translate(c2)
        self.assertEqual(tr.ctx, c2)
        self.assertTrue(hx.is_fp(tr))
        self.assertEqual((tr.ebits(), tr.sbits()), (5, 11))

    def test_z3_convenience_wrappers_and_defaults(self):
        c1 = hx.Context()
        c2 = hx.Context()

        # Default sort & rounding mode start at Float64 & RNE per context
        self.assertTrue(hx.get_default_fp_sort(c1).eq(hx.Float64(c1)))
        self.assertTrue(hx.get_default_rounding_mode(c1).eq(hx.RNE(c1)))

        # set_default_fp_sort(ebits, sbits, ctx) affects FPVal when sort omitted
        hx.set_default_fp_sort(5, 11, c1)
        self.assertTrue(hx.get_default_fp_sort(c1).eq(hx.Float16(c1)))
        self.assertTrue(hx.get_default_fp_sort(c2).eq(hx.Float64(c2)))  # isolated per context
        v_def = hx.FPVal(1.5, ctx=c1)
        self.assertTrue(v_def.sort().eq(hx.Float16(c1)))
        self.assertEqual(v_def.as_double(), 1.5)

        # set_default_fp_sort(FPSortRef) form also works
        hx.set_default_fp_sort(hx.Float32(c1))
        self.assertTrue(hx.get_default_fp_sort(c1).eq(hx.Float32(c1)))

        # set_default_rounding_mode affects FPRef arithmetic operators (+, -, *, /)
        hx.set_default_rounding_mode(hx.RTZ(c1), c1)
        self.assertTrue(hx.get_default_rounding_mode(c1).eq(hx.RTZ(c1)))
        self.assertTrue(hx.get_default_rounding_mode(c2).eq(hx.RNE(c2)))
        s16 = hx.Float16(c1)
        one = hx.FPVal(1.0, s16)
        tiny = hx.FPVal(1, -11, s16)
        sum_rtz = one + tiny
        hx.set_default_rounding_mode(hx.RTP(c1))
        self.assertTrue(hx.get_default_rounding_mode(c1).eq(hx.RTP(c1)))
        sum_rtp = one + tiny
        s = hx.Solver(ctx=c1)
        s.add(hx.BoolVal(True, c1))
        self.assertEqual(s.check(), hx.sat)
        m = s.model()
        self.assertEqual(m.eval(sum_rtz, True).as_double(), 1.0)
        self.assertGreater(m.eval(sum_rtp, True).as_double(), 1.0)

        # fpZero / fpInfinity (and strict bool validation matching Z3)
        pz = hx.fpZero(s16, False)
        nz = hx.fpZero(s16, True)
        pinf = hx.fpInfinity(s16, False)
        ninf = hx.fpInfinity(s16, True)
        self.assertTrue(pz.isZero() and pz.isPositive())
        self.assertTrue(nz.isZero() and nz.isNegative())
        self.assertTrue(pinf.isInf() and pinf.isPositive())
        self.assertTrue(ninf.isInf() and ninf.isNegative())
        with self.assertRaises(hx.HelixException):
            hx.fpZero(s16, "false")
        with self.assertRaises(hx.HelixException):
            hx.fpInfinity(s16, "false")

        # fpFPToFP, fpRealToFP, fpSignedToFP, fpUnsignedToFP, fpBVToFP, fpToFP, fpToFPUnsigned (with explicit ctx=c1)
        rne = hx.RNE(c1)
        s32 = hx.Float32(c1)
        e_fp2fp = hx.fpFPToFP(rne, hx.FPVal(2.5, s16), s32, ctx=c1)
        e_r2fp = hx.fpRealToFP(rne, hx.RealVal("3/2", c1), s16, ctx=c1)
        e_r2fp_py = hx.fpRealToFP(rne, 1.5, s16)
        e_s2fp = hx.fpSignedToFP(rne, hx.BitVecVal(-5, 8, c1), s16, ctx=c1)
        e_u2fp = hx.fpUnsignedToFP(rne, hx.BitVecVal(5, 8, c1), s16, ctx=c1)
        e_bv2fp = hx.fpBVToFP(hx.BitVecVal(0x3C00, 16, c1), s16, ctx=c1)
        e_tofp = hx.fpToFP(rne, hx.FPVal(1.5, s16), s32, ctx=c1)
        e_tofpu = hx.fpToFPUnsigned(rne, hx.BitVecVal(7, 8, c1), s16, ctx=c1)
        self.assertEqual(m.eval(e_fp2fp, True).as_double(), 2.5)
        self.assertEqual(m.eval(e_r2fp, True).as_double(), 1.5)
        self.assertEqual(m.eval(e_r2fp_py, True).as_double(), 1.5)
        self.assertEqual(m.eval(e_s2fp, True).as_double(), -5.0)
        self.assertEqual(m.eval(e_u2fp, True).as_double(), 5.0)
        self.assertEqual(m.eval(e_bv2fp, True).as_double(), 1.0)
        self.assertEqual(m.eval(e_tofp, True).as_double(), 1.5)
        self.assertEqual(m.eval(e_tofpu, True).as_double(), 7.0)
        hx.set_default_rounding_mode(hx.HELIX_OP_FPA_RM_TOWARD_NEGATIVE, c1)
        self.assertTrue(hx.get_default_rounding_mode(c1).eq(hx.RTN(c1)))

    def test_model_builder_eval_omt_and_probes(self):
        # ModelBuilder::evaluate() under ALL logic when bv_model_active_ == False
        c = hx.Context()
        s = hx.Solver(ctx=c)
        s.add(hx.BoolVal(True, c))
        self.assertEqual(s.check(), hx.sat)
        m = s.model()
        s16 = hx.Float16(c)
        rne = hx.RNE(c)
        v_add = m.eval(hx.fpAdd(rne, hx.FPVal(1.5, s16), hx.FPVal(2.5, s16)))
        v_lt = m.eval(hx.fpLT(hx.FPVal(1.5, s16), hx.FPVal(2.5, s16)))
        v_gt = m.eval(hx.fpGT(hx.FPVal(1.5, s16), hx.FPVal(2.5, s16)))
        v_ubv = m.eval(hx.fpToUBV(hx.RTZ(c), hx.FPVal(7.5, s16), 8))
        v_real = m.eval(hx.fpToReal(hx.FPVal(2.5, s16)))
        self.assertEqual(v_add.as_double(), 4.0)
        self.assertTrue(hx.is_true(v_lt))
        self.assertTrue(hx.is_false(v_gt))
        self.assertEqual(v_ubv.as_long(), 7)
        self.assertEqual(v_real.as_fraction(), Fraction(5, 2))

        # Translated snapshot model also evaluates FP expressions accurately
        c2 = hx.Context()
        m2 = m.translate(c2)
        s16_2 = hx.Float16(c2)
        self.assertEqual(
            m2.eval(hx.fpMul(hx.RNE(c2), hx.FPVal(3.0, s16_2), hx.FPVal(2.0, s16_2)), True).as_double(),
            6.0,
        )
        self.assertTrue(hx.is_true(m2.eval(hx.fpEQ(hx.fpPlusZero(s16_2), hx.fpMinusZero(s16_2)), True)))
        self.assertTrue(hx.is_false(m2.eval(hx.fpPlusZero(s16_2) == hx.fpMinusZero(s16_2), True)))

        # Optimize with FP + BV constraints
        opt = hx.Optimize(ctx=c)
        b = hx.BitVec("b", 8, c)
        cond = hx.fpLT(hx.fpUnsignedToFP(rne, b, s16), hx.FPVal(10.0, s16))
        opt.add(cond)
        h = opt.maximize(b)
        self.assertEqual(opt.check(), hx.sat)
        self.assertEqual(opt.upper(h).as_long(), 9)
        self.assertEqual(opt.model()[b].as_long(), 9)
        self.assertTrue(hx.is_true(opt.model().eval(cond, True)))

        # MaxSMT with FP soft constraints under maxres, rc2, linear
        for eng in ("maxres", "rc2", "linear"):
            oc = hx.Context()
            o = hx.Optimize(ctx=oc)
            o.set("maxsat_engine", eng)
            fx, fy = hx.FPs("fx fy", hx.Float16(oc), oc)
            o.add(hx.fpIsNormal(fx), hx.fpIsNormal(fy))
            oh = o.add_soft(hx.fpLT(fx, fy), weight="3", id="c")
            o.add_soft(hx.fpGT(fx, fy), weight="5", id="c")
            self.assertEqual(o.check(), hx.sat)
            self.assertEqual(o.upper(oh).as_long(), 3)

        # GoalMetrics / probes & tactics on pure FP goals (including const Real in to_fp!)
        g = hx.Goal(ctx=c)
        x, y = hx.FPs("x y", s16, c)
        g.add(hx.fpLT(x, y))
        self.assertEqual(hx.Probe("is-qfuf", c)(g), 0.0)
        self.assertEqual(hx.Probe("is-qfbv", c)(g), 0.0)
        self.assertEqual(hx.Probe("is-qfaufbv", c)(g), 0.0)
        self.assertEqual(hx.Probe("is-qfauflia", c)(g), 0.0)
        self.assertEqual(hx.Probe("is-qffp", c)(g), 1.0)
        self.assertEqual(hx.Probe("is-qfbvfp", c)(g), 1.0)
        self.assertEqual(hx.Probe("has-fp", c)(g), 1.0)

        g_const_real = hx.Goal(ctx=c)
        g_const_real.add(x == hx.fpRealToFP(rne, 1.5, s16))
        self.assertEqual(hx.Probe("is-qffp", c)(g_const_real), 1.0)
        self.assertEqual(hx.Probe("is-qfbvfp", c)(g_const_real), 1.0)
        self.assertEqual(hx.Probe("is-qflra", c)(g_const_real), 0.0)

        g_bvfp_real = hx.Goal(ctx=c)
        g_bvfp_real.add(hx.fpLT(hx.fpUnsignedToFP(rne, b, s16), hx.fpRealToFP(rne, 10.0, s16)))
        self.assertEqual(hx.Probe("is-qffp", c)(g_bvfp_real), 0.0)
        self.assertEqual(hx.Probe("is-qfbvfp", c)(g_bvfp_real), 1.0)

        g_sym_real = hx.Goal(ctx=c)
        g_sym_real.add(x == hx.fpRealToFP(rne, hx.Real("sym_r", c), s16))
        self.assertEqual(hx.Probe("is-qffp", c)(g_sym_real), 0.0)
        self.assertEqual(hx.Probe("is-qfbvfp", c)(g_sym_real), 0.0)

        ar = hx.Tactic("qffp", c)(g)
        self.assertEqual(len(ar), 1)
        self.assertFalse(ar[0].inconsistent())
        self.assertEqual(len(ar[0]), 0)

        # Partial FP ops preserved in Optimize model & translated Solver model
        opt_p = hx.Optimize(ctx=c)
        pz = hx.fpZero(s16, False)
        nz = hx.fpZero(s16, True)
        nan16 = hx.fpNaN(s16)
        bp = hx.BitVec("bp", 8, c)
        opt_p.add(hx.fpMin(pz, nz) == pz)
        opt_p.add(hx.fpToUBV(rne, nan16, 8) == hx.BitVecVal(5, 8, c))
        opt_p.add(hx.ULT(bp, 5))
        hp = opt_p.maximize(bp)
        self.assertEqual(opt_p.check(), hx.sat)
        self.assertEqual(hp.upper().as_long(), 4)
        mp = opt_p.model()
        vmin = mp.eval(hx.fpMin(pz, nz), model_completion=False)
        vubv = mp.eval(hx.fpToUBV(rne, nan16, 8), model_completion=False)
        self.assertTrue(vmin.isZero() and vmin.isPositive())
        self.assertEqual(vubv.as_long(), 5)

        c_tr = hx.Context()
        mp_tr = mp.translate(c_tr)
        s16_tr = hx.Float16(c_tr)
        vmin_tr = mp_tr.eval(hx.fpMin(hx.fpZero(s16_tr, False), hx.fpZero(s16_tr, True)), model_completion=False)
        vubv_tr = mp_tr.eval(hx.fpToUBV(hx.RNE(c_tr), hx.fpNaN(s16_tr), 8), model_completion=False)
        self.assertTrue(vmin_tr.isZero() and vmin_tr.isPositive())
        self.assertEqual(vubv_tr.as_long(), 5)


if __name__ == "__main__":
    unittest.main()
