"""Comprehensive tests for FiniteField (QF_FF) support in the Helix Python API."""

import unittest

import helix as hx


BN254_PRIME = 21888242871839275222246405745257275088548364400416034343698204186575808495617
BLS12_381_PRIME = (
    52435875175126190479447740508185965837690552500527637822603658699938581184513
)


class TestFiniteFieldPythonAPI(unittest.TestCase):
    def test_sorts_and_validation(self):
        c = hx.Context()
        f7 = hx.FiniteFieldSort(7, c)
        f7_str = hx.FiniteFieldSort("7", c)
        fbig = hx.FiniteFieldSort(BN254_PRIME, c)

        self.assertTrue(hx.is_ff_sort(f7))
        self.assertEqual(f7.kind(), hx.HELIX_FINITE_FIELD_SORT)
        self.assertEqual(f7.size(), 7)
        self.assertEqual(f7.size_string(), "7")
        self.assertEqual(f7, f7_str)
        self.assertEqual(str(f7), "FiniteField(7)")
        self.assertEqual(fbig.size(), BN254_PRIME)
        self.assertEqual(fbig.size_string(), str(BN254_PRIME))
        self.assertNotEqual(f7, fbig)

        for bad in (0, 1, 4, 9, 15, -7, "not_a_prime", ""):
            with self.assertRaises(hx.HelixException):
                hx.FiniteFieldSort(bad, c)

    def test_numerals_constructors_and_operators(self):
        c = hx.Context()
        f7 = hx.FiniteFieldSort(7, c)

        v_neg = hx.FiniteFieldVal(-1, f7)
        v_big = hx.FiniteFieldVal(100, 7, c)
        self.assertTrue(hx.is_ff(v_neg) and hx.is_ff_value(v_neg))
        self.assertEqual(v_neg.as_long(), 6)
        self.assertEqual(v_neg.py_value(), 6)
        self.assertEqual(v_neg.as_string(), "6")
        self.assertEqual(v_big.as_long(), 100 % 7)

        x, y, z = hx.FiniteFields("x y z", f7)
        vec = hx.FiniteFieldVector("b", 3, f7)
        self.assertEqual(len(vec), 3)
        self.assertTrue(hx.is_ff(x) and not hx.is_ff_value(x))
        self.assertEqual(x.size(), 7)

        e_add = x + y
        e_sub = x - 3
        e_rsub = 3 - x
        e_mul = 2 * x * y
        e_neg = -x
        e_pow0 = x**0
        e_pow1 = x**1
        e_pow3 = x**3
        e_bitsum = hx.FFBitsum(vec)
        e_sum = hx.Sum(x, y, z)
        e_prod = hx.Product(x, y, z)

        self.assertEqual(e_add.decl().kind(), hx.HELIX_OP_FF_ADD)
        self.assertEqual(e_sub.decl().kind(), hx.HELIX_OP_FF_SUB)
        self.assertEqual(e_rsub.decl().kind(), hx.HELIX_OP_FF_SUB)
        self.assertEqual(e_mul.decl().kind(), hx.HELIX_OP_FF_MUL)
        self.assertEqual(e_neg.decl().kind(), hx.HELIX_OP_FF_NEG)
        self.assertEqual(e_bitsum.decl().kind(), hx.HELIX_OP_FF_BITSUM)
        self.assertEqual(e_sum.decl().kind(), hx.HELIX_OP_FF_ADD)
        self.assertEqual(e_prod.decl().kind(), hx.HELIX_OP_FF_MUL)
        self.assertTrue(hx.is_ff_value(e_pow0) and e_pow0.as_long() == 1)
        self.assertTrue(e_pow1.eq(x))
        self.assertEqual(e_pow3.decl().kind(), hx.HELIX_OP_FF_MUL)

        # Pretty-printing smoke checks
        self.assertIn("+", str(e_add))
        self.assertIn("-", str(e_sub))
        self.assertIn("*", str(e_mul))
        self.assertIn("FFBitsum", str(e_bitsum))

        # Cross-field mismatch and invalid exponent must raise
        f13 = hx.FiniteFieldSort(13, c)
        w = hx.FiniteField("w", f13)
        with self.assertRaises(hx.HelixException):
            _ = x + w
        with self.assertRaises(hx.HelixException):
            _ = x**(-1)

    def test_solve_small_and_bitsum(self):
        c = hx.Context()
        f7 = hx.FiniteFieldSort(7, c)
        x, y = hx.FiniteFields("x y", f7)
        b0, b1, b2 = hx.FiniteFields("b0 b1 b2", f7)

        s = hx.Solver(ctx=c)
        # x^2 == 2 (mod 7) -> x in {3, 4}; y == -x; bitsum(b0, b1, b2) == 6 -> (0, 1, 1)
        s.add(x**2 == 2)
        s.add(y == -x)
        for b in (b0, b1, b2):
            s.add(b * (b - 1) == 0)
        s.add(hx.FFBitsum(b0, b1, b2) == 6)

        self.assertEqual(s.check(), hx.sat)
        m = s.model()
        xv = m.eval(x, model_completion=True)
        yv = m.eval(y, model_completion=True)
        self.assertIsInstance(xv, hx.FiniteFieldNumRef)
        self.assertEqual((xv.as_long() ** 2) % 7, 2)
        self.assertEqual((xv.as_long() + yv.as_long()) % 7, 0)
        self.assertEqual(m.eval(b0, model_completion=True).as_long(), 0)
        self.assertEqual(m.eval(b1, model_completion=True).as_long(), 1)
        self.assertEqual(m.eval(b2, model_completion=True).as_long(), 1)

        # Quadratic non-residue mod 7: x^2 == 3 is UNSAT
        s.push()
        s.add(x**2 == 3)
        self.assertEqual(s.check(), hx.unsat)
        s.pop()
        self.assertEqual(s.check(), hx.sat)

    def test_cryptographic_large_primes(self):
        c = hx.Context()
        for p in (BN254_PRIME, BLS12_381_PRIME):
            fp = hx.FiniteFieldSort(p, c)
            x, y = hx.FiniteFields("x y", fp)
            s = hx.Solver(ctx=c)
            # 3*x + 5 == 0 and y == x * 2  =>  x = (-5) * 3^{-1} mod p
            s.add(3 * x + 5 == 0)
            s.add(y == 2 * x)
            self.assertEqual(s.check(), hx.sat)
            m = s.model()
            xv = m.eval(x, model_completion=True).as_long()
            yv = m.eval(y, model_completion=True).as_long()
            self.assertEqual((3 * xv + 5) % p, 0)
            self.assertEqual(yv, (2 * xv) % p)

            # Multiplicative inverse soundness check: (x == 0 /\ x*y == 1) is UNSAT
            s2 = hx.Solver(ctx=c)
            a, inv = hx.FiniteFields("a inv", fp)
            is_zero = hx.FiniteField("is_zero", fp)
            s2.add(a * is_zero == 0)
            s2.add(a * inv + is_zero == 1)
            s2.add(a == 0)
            s2.add(is_zero != 1)
            self.assertEqual(s2.check(), hx.unsat)

    def test_multi_field_uf_arrays_and_assumptions(self):
        c = hx.Context()
        f7 = hx.FiniteFieldSort(7, c)
        f13 = hx.FiniteFieldSort(13, c)
        a, b = hx.FiniteFields("a b", f7)
        u, v = hx.FiniteFields("u v", f13)
        fn = hx.Function("fn", f7, f13)
        arr = hx.Array("arr", f7, f13)
        flag = hx.Bool("flag", c)

        s = hx.Solver(ctx=c)
        s.add(a**2 == 2)
        s.add(a + b == 0)
        s.add(u**2 == 3)
        s.add(fn(a) == u)
        s.add(hx.Select(hx.Store(arr, a, u), a) == fn(a))
        s.add(v == hx.If(flag, u, u + 1))

        self.assertEqual(s.check(flag), hx.sat)
        m = s.model()
        self.assertEqual(m.eval(u, True).as_long(), m.eval(v, True).as_long())
        self.assertEqual((m.eval(a, True).as_long() ** 2) % 7, 2)
        self.assertEqual((m.eval(u, True).as_long() ** 2) % 13, 3)

        # Assumption forcing contradiction a == b in F_7 when a^2 == 2 and a + b == 0
        self.assertEqual(s.check(a == b), hx.unsat)

    def test_smtlib2_roundtrip(self):
        c = hx.Context()
        s = hx.Solver(ctx=c)
        s.from_string(
            "(set-logic QF_FF)\n"
            "(declare-const x (_ FiniteField 11))\n"
            "(assert (= (ff.mul x x) (as ff4 (_ FiniteField 11))))\n"
            "(assert (not (= x (as ff2 (_ FiniteField 11)))))\n"
        )
        self.assertEqual(s.check(), hx.sat)
        m = s.model()
        x = hx.FiniteField("x", 11, c)
        xv = m.eval(x, model_completion=True)
        self.assertIsInstance(xv, hx.FiniteFieldNumRef)
        self.assertEqual(xv.as_long(), 9)


if __name__ == "__main__":
    unittest.main()
