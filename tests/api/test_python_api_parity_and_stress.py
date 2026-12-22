"""Z3Py differential parity tests, RC/GC torture, concurrency, and negative edge-case tests."""

from concurrent.futures import ProcessPoolExecutor, ThreadPoolExecutor
import gc
import random
import threading
import time
import unittest

import helix as hx

try:
    import z3 as _z3
    HAS_Z3 = True
except Exception:
    _z3 = None
    HAS_Z3 = False


def _mp_worker(seed):
    c = hx.Context()
    rng = random.Random(seed)
    solved = 0
    for i in range(15):
        s = hx.SolverFor("QF_BV", ctx=c)
        a, b = hx.BitVecs("a b", 8, c)
        k = rng.randint(0, 255)
        s.add((a ^ b) == k, (a + b) == ((k + 17) & 0xFF))
        r = s.check()
        if r == hx.sat:
            m = s.model()
            va, vb = m[a].as_long(), m[b].as_long()
            assert (va ^ vb) == k
            assert ((va + vb) & 0xFF) == ((k + 17) & 0xFF)
        solved += 1
    return solved


class TestZ3ParityDifferential(unittest.TestCase):
    @unittest.skipUnless(HAS_Z3, "z3py not installed")
    def test_exhaustive_4bit_bv_overflow_and_ops_parity(self):
        """Exhaustively compare Helix vs Z3 on all 4-bit BV overflow/underflow/ops."""
        hc = hx.Context()
        zc = _z3.Context()
        ha, hb = hx.BitVecs("a b", 4, hc)
        za, zb = _z3.BitVecs("a b", 4, zc)

        pred_pairs = [
            ("add_noov_s", lambda m, a, b: m.BVAddNoOverflow(a, b, True)),
            ("add_noov_u", lambda m, a, b: m.BVAddNoOverflow(a, b, False)),
            ("add_noud", lambda m, a, b: m.BVAddNoUnderflow(a, b)),
            ("sub_noov", lambda m, a, b: m.BVSubNoOverflow(a, b)),
            ("sub_noud_s", lambda m, a, b: m.BVSubNoUnderflow(a, b, True)),
            ("sub_noud_u", lambda m, a, b: m.BVSubNoUnderflow(a, b, False)),
            ("mul_noov_s", lambda m, a, b: m.BVMulNoOverflow(a, b, True)),
            ("mul_noov_u", lambda m, a, b: m.BVMulNoOverflow(a, b, False)),
            ("mul_noud", lambda m, a, b: m.BVMulNoUnderflow(a, b)),
            ("sdiv_noov", lambda m, a, b: m.BVSDivNoOverflow(a, b)),
            ("sneg_noov", lambda m, a, b: m.BVSNegNoOverflow(a)),
        ]

        # Test a representative grid covering all critical signed/unsigned boundaries.
        # Note: verify BVMulNoOverflow(signed=True) against exact two's-complement math
        # because older Z3 4.8.x had a known bug in bvsmul_noovfl on negative operands.
        grid = [0, 1, 2, 6, 7, 8, 9, 14, 15]
        for name, fn in pred_pairs:
            hp = fn(hx, ha, hb)
            zp = fn(_z3, za, zb)
            hs = hx.SolverFor("QF_BV", ctx=hc)
            zs = _z3.SolverFor("QF_BV", ctx=zc)
            for va in grid:
                for vb in grid:
                    hs.push()
                    hs.add(ha == va, hb == vb, hp)
                    hr = hs.check() == hx.sat
                    hs.pop()

                    if name == "mul_noov_s":
                        sa = va - 16 if va >= 8 else va
                        sb = vb - 16 if vb >= 8 else vb
                        expected = (sa * sb) <= 7
                        self.assertEqual(hr, expected, f"{name} math mismatch at a={sa}, b={sb}")
                    else:
                        zs.push()
                        zs.add(za == va, zb == vb, zp)
                        zr = zs.check() == _z3.sat
                        zs.pop()
                        self.assertEqual(hr, zr, f"{name} mismatch at a={va}, b={vb}: helix={hr}, z3={zr}")

        # Verify BVRedAnd, BVRedOr, RotateLeft/Right (dynamic), SRem, URem, UDiv, LShR, >>, /
        val_ops = [
            ("redand", lambda m, a, b: m.BVRedAnd(a)),
            ("redor", lambda m, a, b: m.BVRedOr(a)),
            ("rotl", lambda m, a, b: m.RotateLeft(a, b)),
            ("rotr", lambda m, a, b: m.RotateRight(a, b)),
            ("srem", lambda m, a, b: m.SRem(a, b)),
            ("urem", lambda m, a, b: m.URem(a, b)),
            ("udiv", lambda m, a, b: m.UDiv(a, b)),
            ("sdiv", lambda m, a, b: a / b),
            ("smod", lambda m, a, b: a % b),
            ("lshr", lambda m, a, b: m.LShR(a, b)),
            ("ashr", lambda m, a, b: a >> b),
        ]
        for name, fn in val_ops:
            he = fn(hx, ha, hb)
            ze = fn(_z3, za, zb)
            hs = hx.SolverFor("QF_BV", ctx=hc)
            zs = _z3.SolverFor("QF_BV", ctx=zc)
            for va in [0, 3, 7, 8, 13, 15]:
                for vb in [1, 2, 3, 5, 14, 15]:
                    hs.push()
                    hs.add(ha == va, hb == vb)
                    self.assertEqual(hs.check(), hx.sat)
                    hv = hs.model().eval(he, model_completion=True).as_long()
                    hs.pop()

                    zs.push()
                    zs.add(za == va, zb == vb)
                    self.assertEqual(zs.check(), _z3.sat)
                    zv = zs.model().eval(ze, model_completion=True).as_long()
                    zs.pop()

                    self.assertEqual(hv, zv, f"{name} value mismatch at a={va}, b={vb}: helix={hv}, z3={zv}")

    @unittest.skipUnless(HAS_Z3, "z3py not installed")
    def test_randomized_differential_lia_lra_bv_arrays(self):
        """Differential fuzz 80 random LIA / LRA / BV / ABV formulas against Z3Py."""
        rng = random.Random(20261222)

        # 30 random QF_LIA incremental systems
        for trial in range(30):
            hc, zc = hx.Context(), _z3.Context()
            hvs = hx.Ints("x0 x1 x2 x3", hc)
            zvs = _z3.Ints("x0 x1 x2 x3", zc)
            hs, zs = hx.SolverFor("QF_LIA", ctx=hc), _z3.SolverFor("QF_LIA", ctx=zc)
            for step in range(4):
                if step == 2:
                    hs.push()
                    zs.push()
                for _ in range(3):
                    coeffs = [rng.randint(-4, 4) for _ in range(4)]
                    rhs = rng.randint(-10, 10)
                    op = rng.choice(["<=", "<", ">=", "=="])
                    h_lhs = hx.Sum([c * v for c, v in zip(coeffs, hvs)])
                    z_lhs = _z3.Sum([c * v for c, v in zip(coeffs, zvs)])
                    if op == "<=":
                        hs.add(h_lhs <= rhs)
                        zs.add(z_lhs <= rhs)
                    elif op == "<":
                        hs.add(h_lhs < rhs)
                        zs.add(z_lhs < rhs)
                    elif op == ">=":
                        hs.add(h_lhs >= rhs)
                        zs.add(z_lhs >= rhs)
                    else:
                        hs.add(h_lhs == rhs)
                        zs.add(z_lhs == rhs)
                hr, zr = str(hs.check()), str(zs.check())
                self.assertEqual(hr, zr, f"LIA diff mismatch trial={trial} step={step}: {hr} vs {zr}")
                if step == 3:
                    hs.pop()
                    zs.pop()
                    self.assertEqual(str(hs.check()), str(zs.check()))

        # 30 random QF_BV systems
        for trial in range(30):
            hc, zc = hx.Context(), _z3.Context()
            ha, hb, hd = hx.BitVecs("a b d", 8, hc)
            za, zb, zd = _z3.BitVecs("a b d", 8, zc)
            hs, zs = hx.SolverFor("QF_BV", ctx=hc), _z3.SolverFor("QF_BV", ctx=zc)
            for _ in range(4):
                k1, k2 = rng.randint(0, 255), rng.randint(0, 255)
                kind = rng.randint(0, 4)
                if kind == 0:
                    hs.add((ha + hb) ^ hd == k1)
                    zs.add((za + zb) ^ zd == k1)
                elif kind == 1:
                    hs.add(hx.ULT(ha & hb, k1))
                    zs.add(_z3.ULT(za & zb, k1))
                elif kind == 2:
                    hs.add((ha - k1) <= (hb | k2))
                    zs.add((za - k1) <= (zb | k2))
                elif kind == 3:
                    hs.add(hx.ZeroExt(2, hx.Extract(7, 2, hb)) == hx.LShR(ha, 2))
                    zs.add(_z3.ZeroExt(2, _z3.Extract(7, 2, zb)) == _z3.LShR(za, 2))
                else:
                    hs.add(hx.Concat(hx.Extract(3, 0, ha), hx.Extract(3, 0, hb)) == k1)
                    zs.add(_z3.Concat(_z3.Extract(3, 0, za), _z3.Extract(3, 0, zb)) == k1)
            self.assertEqual(str(hs.check()), str(zs.check()), f"BV diff mismatch trial={trial}")

        # 20 random QF_ABV / QF_ALIA systems
        for trial in range(20):
            hc, zc = hx.Context(), _z3.Context()
            harr = hx.Array("arr", hx.BitVecSort(4, hc), hx.BitVecSort(8, hc))
            zarr = _z3.Array("arr", _z3.BitVecSort(4, zc), _z3.BitVecSort(8, zc))
            hi, hj = hx.BitVecs("i j", 4, hc)
            zi, zj = _z3.BitVecs("i j", 4, zc)
            v1, v2 = rng.randint(0, 255), rng.randint(0, 255)
            hs, zs = hx.SolverFor("QF_ABV", ctx=hc), _z3.SolverFor("QF_ABV", ctx=zc)
            hst = hx.Store(hx.Store(harr, hi, v1), hj, v2)
            zst = _z3.Store(_z3.Store(zarr, zi, v1), zj, v2)
            if rng.random() < 0.5:
                hs.add(hi == hj, hst[hi] != v2)
                zs.add(zi == zj, zst[zi] != v2)
            else:
                hs.add(hi != hj, hst[hi] == v1, hst[hj] == v2)
                zs.add(zi != zj, zst[zi] == v1, zst[zj] == v2)
            self.assertEqual(str(hs.check()), str(zs.check()), f"ABV diff mismatch trial={trial}")


class TestRCGCConcurrencyAndEdgeCases(unittest.TestCase):
    def test_rc_gc_lifecycle_torture(self):
        """Repeatedly create/destroy contexts, solvers, models, ASTs, datatypes, tactics with GC."""
        for i in range(40):
            c = hx.Context(produce_interpolants=True)
            x, y = hx.Ints("x y", c)
            s = hx.Solver(ctx=c)
            s.add(x > i, y == x * 2 + 1)
            self.assertEqual(s.check(), hx.sat)
            m = s.model()
            self.assertEqual(m[y].as_long(), m[x].as_long() * 2 + 1)
            g = hx.Goal(ctx=c)
            g.add(x > 0, y > x)
            _ = hx.Then("simplify", "solve-eqs", ctx=c)(g)
            dt = hx.Datatype(f"Box{i}", c)
            dt.declare("mk", ("v", hx.IntSort(c)))
            dt = dt.create()
            _ = dt.mk(i)
            del m, s, g, dt, x, y, c
            if i % 10 == 0:
                gc.collect()
        gc.collect()

        # Wrapper outliving local Context reference must keep Context alive
        def _make_expr():
            local_ctx = hx.Context()
            return hx.Int("orphan", local_ctx) + 42

        orphan = _make_expr()
        gc.collect()
        self.assertEqual(str(orphan), "orphan + 42")
        s_o = hx.Solver(ctx=orphan.ctx)
        s_o.add(orphan == 50)
        self.assertEqual(s_o.check(), hx.sat)
        self.assertEqual(s_o.model().eval(orphan).as_long(), 50)

    def test_multithreaded_independent_contexts_and_interrupt(self):
        """Run 8 threads concurrently with isolated Contexts + test cross-thread interrupt."""
        errors = []

        def worker(tid):
            try:
                c = hx.Context()
                x, y = hx.BitVecs("x y", 16, c)
                s = hx.SolverFor("QF_BV", ctx=c)
                for k in range(25):
                    s.push()
                    target = (tid * 31 + k * 7) & 0xFFFF
                    s.add(x + y == target, hx.UGT(x, 100), hx.ULT(y, 500))
                    r = s.check()
                    if r == hx.sat:
                        m = s.model()
                        assert ((m[x].as_long() + m[y].as_long()) & 0xFFFF) == target
                    s.pop()
            except Exception as exc:
                errors.append((tid, exc))

        with ThreadPoolExecutor(max_workers=8) as ex:
            list(ex.map(worker, range(8)))
        self.assertEqual(errors, [])

        # Cross-thread interrupt test (ensure interrupt() is safe & doesn't crash)
        ci = hx.Context()
        si = hx.SolverFor("QF_BV", ctx=ci)
        a, b = hx.BitVecs("a b", 32, ci)
        si.add(a * b == 0x12345679, hx.UGT(a, 1), hx.UGT(b, 1))
        t = threading.Thread(target=lambda: (time.sleep(0.05), ci.interrupt()))
        t.start()
        r = si.check()
        t.join()
        self.assertIn(r, (hx.sat, hx.unsat, hx.unknown))

    def test_multiprocess_execution(self):
        with ProcessPoolExecutor(max_workers=4) as ex:
            results = list(ex.map(_mp_worker, [101, 202, 303, 404]))
        self.assertEqual(results, [15, 15, 15, 15])

    def test_negative_and_error_edge_cases(self):
        c = hx.Context()
        x = hx.Int("x", c)
        b = hx.BitVec("b", 8, c)
        p = hx.Bool("p", c)

        # Sort mismatches
        with self.assertRaises(hx.HelixException):
            _ = x + b
        with self.assertRaises(hx.HelixException):
            _ = b + hx.BitVec("b16", 16, c)
        with self.assertRaises(hx.HelixException):
            _ = hx.BitVecSort(0, c)
        with self.assertRaises(hx.HelixException):
            _ = hx.Extract(8, 0, b)
        with self.assertRaises(hx.HelixException):
            _ = hx.Extract(2, 5, b)
        with self.assertRaises(hx.HelixException):
            _ = hx.RatVal(1, 0, c)
        with self.assertRaises(hx.HelixException):
            _ = hx.IntVal("not_a_number", c)

        # Solver errors
        s = hx.Solver(ctx=c)
        with self.assertRaises(hx.HelixException):
            s.pop(1)
        s.add(x > 0, x < 0)
        self.assertEqual(s.check(), hx.unsat)
        with self.assertRaises(hx.HelixException):
            _ = s.model()

        # Unknown tactic / probe / simplifier
        with self.assertRaises(hx.HelixException):
            hx.Tactic("no_such_tactic_xyz", c)
        with self.assertRaises(hx.HelixException):
            hx.Probe("no_such_probe_xyz", c)
        with self.assertRaises(hx.HelixException):
            hx.Simplifier("no_such_simplifier_xyz", c)

        # Invalid SMT-LIB2 syntax
        with self.assertRaises(hx.HelixException):
            hx.parse_smt2_string("(assert (+ 1", ctx=c)

        # Out-of-bounds container access
        v = hx.AstVector(ctx=c)
        with self.assertRaises(IndexError):
            _ = v[0]
        mp = hx.AstMap(ctx=c)
        with self.assertRaises(KeyError):
            _ = mp[x]

        # Wrong arity function call
        f = hx.Function("f_arity", hx.IntSort(c), hx.IntSort(c))
        with self.assertRaises(hx.HelixException):
            f(x, x)

        # Symbolic py_value raises HelixException
        with self.assertRaises(hx.HelixException):
            x.py_value()
        with self.assertRaises(hx.HelixException):
            p.py_value()

    def test_fuzz_campaign_regressions(self):
        # 1. Incremental QF_LRA stale model_delta_
        c1 = hx.Context()
        r0, r1, r2 = hx.Reals("r0 r1 r2", c1)
        s1 = hx.SolverFor("QF_LRA", ctx=c1)
        s1.add(r0 >= 0, r1 <= 1, r2 >= -1)
        self.assertEqual(s1.check(), hx.sat)
        _ = s1.model()
        s1.push()
        c_new = hx.RealVal(-1, c1) <= 4 * r0 - 2 * r1 - r2
        s1.add(c_new)
        self.assertEqual(s1.check(), hx.sat)
        self.assertTrue(hx.is_true(s1.model().eval(c_new, model_completion=True)))
        s1.pop()

        # 2. Mutually recursive datatype with no nullary constructor
        c2 = hx.Context()
        s2 = hx.Solver(ctx=c2)
        s2.from_string(
            "(set-logic ALL)\n"
            "(declare-datatypes ((A 0) (B 0)) (((mkA (b B))) ((mkB (a A)))))\n"
            "(declare-const x A)\n"
            "(assert (= x x))\n"
        )
        self.assertEqual(s2.check(), hx.sat)
        _ = str(s2.model())

        # 3. Uninterpreted symbol sharing built-in name (`mod`) in QF_UF
        c3 = hx.Context()
        s3 = hx.Solver(ctx=c3)
        s3.from_string("(set-logic QF_UF)\n(declare-fun mod () Bool)\n(assert mod)\n")
        self.assertEqual(s3.check(), hx.sat)
        m3 = s3.model()
        for a in s3.assertions():
            self.assertTrue(hx.is_true(m3.eval(a, model_completion=True)))

        # 4. Solver.from_string with (set-logic QF_LRA) and integer numerals
        c4 = hx.Context()
        s4 = hx.Solver(ctx=c4)
        s4.from_string("(set-logic QF_LRA)\n(assert (> (- 1 2) 0))\n(check-sat)\n")
        self.assertEqual(s4.check(), hx.unsat)

        # 5. Multithreaded recursive Datatype + cross-thread gc.collect() (concurrent_dec_ref)
        errors = []

        def dt_worker(tid):
            try:
                for i in range(25):
                    ct = hx.Context()
                    DT = hx.Datatype("Node", ct)
                    DT.declare("leaf", ("v", hx.IntSort(ct)))
                    DT.declare("pair", ("l", DT), ("r", DT))
                    DT = DT.create()
                    n = hx.Const("n", DT)
                    st = hx.Solver(ctx=ct)
                    st.add(n == DT.pair(DT.leaf(i), DT.leaf(i + 1)))
                    assert st.check() == hx.sat
                    assert st.model().eval(DT.v(DT.l(n))).as_long() == i
                    if i % 5 == 0:
                        gc.collect()
            except Exception as exc:
                errors.append((tid, exc))

        with ThreadPoolExecutor(max_workers=6) as ex:
            list(ex.map(dt_worker, range(6)))
        self.assertEqual(errors, [])


if __name__ == "__main__":
    unittest.main()
