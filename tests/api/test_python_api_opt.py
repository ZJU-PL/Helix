"""Comprehensive tests and Z3 differential checks for Helix's Optimize / OMT API."""

import copy
from fractions import Fraction
import gc
import io
import os
import random
import sys
import tempfile
import threading
import unittest
import weakref
from contextlib import redirect_stderr, redirect_stdout

import helix

try:
    import z3
    HAS_Z3 = True
except ImportError:
    HAS_Z3 = False


def _frac_from_helix(e):
    s = str(e)
    if e.is_int():
        return Fraction(e.as_long())
    return e.as_fraction()


def _val_tuple_from_helix(vec):
    """Normalize [inf_coeff, finite, eps_coeff] to (inf_sign, Fraction, eps_sign)."""
    inf_c = vec[0].as_long()
    fin = _frac_from_helix(vec[1])
    eps_c = vec[2].as_long()
    return (
        0 if inf_c == 0 else (1 if inf_c > 0 else -1),
        Fraction(0) if inf_c != 0 else fin,
        0 if (inf_c != 0 or eps_c == 0) else (1 if eps_c > 0 else -1),
    )


def _val_tuple_from_z3(vec):
    inf_c = vec[0].as_long()
    if inf_c != 0:
        return (1 if inf_c > 0 else -1, Fraction(0), 0)
    f = vec[1]
    fin = Fraction(f.as_long()) if z3.is_int_value(f) else f.as_fraction()
    e = vec[2]
    eps_c = Fraction(e.as_long()) if z3.is_int_value(e) else e.as_fraction()
    return (0, fin, 0 if eps_c == 0 else (1 if eps_c > 0 else -1))


class TestPythonOptimizeAPI(unittest.TestCase):
    def test_basic_maximize_minimize_and_context_manager(self):
        x, y = helix.Ints("x y")
        opt = helix.Optimize()
        opt.add(x >= 0, y >= 0, x + y <= 10)
        hx = opt.maximize(x)
        hy = opt.minimize(y)
        self.assertEqual(opt.check(), helix.sat)
        self.assertEqual(hx.value().as_long(), 10)
        self.assertEqual(opt.upper(hx).as_long(), 10)
        self.assertEqual(opt.lower(hx).as_long(), 10)
        self.assertEqual(hy.value().as_long(), 0)
        m = opt.model()
        self.assertEqual(m[x].as_long(), 10)
        self.assertEqual(m[y].as_long(), 0)

        with opt:
            opt += x <= 4
            self.assertEqual(opt.check(), helix.sat)
            self.assertEqual(hx.value().as_long(), 4)
        self.assertEqual(opt.check(), helix.sat)
        self.assertEqual(hx.value().as_long(), 10)

    def test_strict_real_and_unbounded(self):
        y = helix.Real("y")
        opt = helix.Optimize()
        opt.add(y < 5)
        h = opt.maximize(y)
        self.assertEqual(opt.check(), helix.sat)
        uv = _val_tuple_from_helix(opt.upper_values(h))
        self.assertEqual(uv, (0, Fraction(5), -1))
        self.assertLess(opt.model()[y].as_fraction(), Fraction(5))

        opt2 = helix.Optimize()
        opt2.add(y <= 5, y != 5)
        h2 = opt2.maximize(y)
        self.assertEqual(opt2.check(), helix.sat)
        self.assertEqual(_val_tuple_from_helix(opt2.upper_values(h2)), (0, Fraction(5), -1))
        self.assertNotEqual(opt2.model()[y].as_fraction(), Fraction(5))

        opt3 = helix.Optimize()
        opt3.add(y >= 0)
        h3 = opt3.maximize(y)
        self.assertEqual(opt3.check(), helix.sat)
        self.assertEqual(_val_tuple_from_helix(opt3.upper_values(h3)), (1, Fraction(0), 0))
        self.assertEqual(str(h3.value()), "oo")

        opt4 = helix.Optimize()
        opt4.add(y <= 10)
        h4 = opt4.minimize(y)
        self.assertEqual(opt4.check(), helix.sat)
        self.assertEqual(_val_tuple_from_helix(opt4.lower_values(h4)), (-1, Fraction(0), 0))

    def test_bv_objectives_unsigned(self):
        bv = helix.BitVec("bv", 4)
        opt = helix.Optimize()
        opt.add(bv != 15)
        h = opt.maximize(bv)
        self.assertEqual(opt.check(), helix.sat)
        self.assertTrue(h.value().is_int())
        self.assertEqual(h.value().as_long(), 14)
        self.assertEqual(opt.model()[bv].as_long(), 14)

        opt2 = helix.Optimize()
        opt2.add(bv != 0)
        h2 = opt2.minimize(bv)
        self.assertEqual(opt2.check(), helix.sat)
        self.assertEqual(h2.value().as_long(), 1)
        self.assertEqual(opt2.model()[bv].as_long(), 1)

    def test_maxsmt_weights_and_groups(self):
        a, b, c = helix.Bools("a b c")
        for eng in ("maxres", "linear"):
            opt = helix.Optimize()
            opt.set(maxsat_engine=eng)
            opt.add(helix.Not(helix.And(a, b)))
            ha = opt.add_soft(a, 3)
            opt.add_soft(b, 5)
            opt.add_soft(c, Fraction(3, 2), id="grp2")
            opt.add_soft(helix.Not(c), 0.75, id="grp2")
            self.assertEqual(opt.check(), helix.sat)
            self.assertEqual(ha.value().as_long(), 3)
            m = opt.model()
            self.assertFalse(helix.is_true(m[a]))
            self.assertTrue(helix.is_true(m[b]))
            self.assertTrue(helix.is_true(m[c]))

        # List form of add_soft.
        opt2 = helix.Optimize()
        opt2.add(helix.Not(helix.And(a, b)))
        hs = opt2.add_soft([a, b], "2", id="lst")
        self.assertEqual(len(hs), 2)
        self.assertEqual(opt2.check(), helix.sat)
        self.assertEqual(hs[0].value().as_long(), 2)

    def test_box_and_pareto(self):
        p, q = helix.Ints("p q")
        opt_box = helix.Optimize()
        opt_box.set(priority="box")
        opt_box.add(p >= 0, q >= 0, p + q <= 5)
        hp = opt_box.maximize(p)
        hq = opt_box.maximize(q)
        self.assertEqual(opt_box.check(), helix.sat)
        self.assertEqual(hp.value().as_long(), 5)
        self.assertEqual(hq.value().as_long(), 5)

        opt_par = helix.Optimize()
        opt_par.set(priority="pareto")
        opt_par.add(p >= 0, q >= 0, p + q <= 2)
        opt_par.maximize(p)
        opt_par.maximize(q)
        pts = []
        while opt_par.check() == helix.sat:
            m = opt_par.model()
            pts.append((m[p].as_long(), m[q].as_long()))
        self.assertEqual(sorted(pts), [(0, 2), (1, 1), (2, 0)])

    def test_tracking_assumptions_meta_io_and_translate(self):
        c1 = helix.Context()
        x = helix.Int("x", ctx=c1)
        t1, t2 = helix.Bools("t1 t2", ctx=c1)
        opt = helix.Optimize(ctx=c1)
        opt.set_initial_value(x, 3)
        opt.assert_and_track(x <= 5, t1)
        opt.assert_and_track(x >= 10, "t2")
        self.assertEqual(opt.check(), helix.unsat)
        self.assertEqual(len(opt.unsat_core()), 2)

        # Assumptions.
        opt_a = helix.Optimize(ctx=c1)
        opt_a.add(x <= 5)
        hx = opt_a.maximize(x)
        self.assertEqual(opt_a.check(x >= 10), helix.unsat)
        self.assertEqual(opt_a.check(x >= 2), helix.sat)
        self.assertEqual(hx.value().as_long(), 5)

        # Introspection helpers.
        self.assertEqual(len(opt_a.assertions()), 1)
        self.assertEqual(len(opt_a.objectives()), 1)
        self.assertGreaterEqual(len(opt_a.statistics()), 2)
        self.assertGreaterEqual(opt_a.param_descrs().size(), 4)
        self.assertIn("maximize", opt_a.sexpr())
        self.assertEqual(opt_a.reason_unknown(), "")
        buf = io.StringIO()
        with redirect_stdout(buf):
            opt_a.help()
        self.assertIn("priority", buf.getvalue())

        # copy / deepcopy / translate.
        opt_cp = copy.copy(opt_a)
        self.assertEqual(opt_cp.check(), helix.sat)
        self.assertEqual(opt_cp.upper(hx).as_long(), 5)
        opt_dcp = copy.deepcopy(opt_a)
        self.assertEqual(opt_dcp.check(), helix.sat)

        c2 = helix.Context()
        opt_t = opt_a.translate(c2)
        self.assertEqual(opt_t.check(), helix.sat)
        self.assertEqual(opt_t.upper(hx).as_long(), 5)

        # from_string (referencing pre-declared symbol + ignoring check-sat/get-objectives).
        opt_s = helix.Optimize(ctx=c1)
        opt_s.from_string("(assert (<= x 7)) (maximize x) (check-sat) (get-objectives)")
        self.assertEqual(opt_s.check(), helix.sat)
        self.assertEqual(opt_s.objectives()[0].sexpr(), "x")
        h_s = helix.OptimizeObjective(opt_s, 0, True)
        self.assertEqual(h_s.value().as_long(), 7)

        # from_file.
        with tempfile.NamedTemporaryFile("w", suffix=".smt2", delete=False) as tf:
            tf.write("(declare-const k Int)\n(assert (>= k 4))\n(minimize k)\n(check-sat)\n")
            fname = tf.name
        try:
            opt_f = helix.Optimize()
            opt_f.from_file(fname)
            self.assertEqual(opt_f.check(), helix.sat)
            self.assertEqual(helix.OptimizeObjective(opt_f, 0, False).value().as_long(), 4)
        finally:
            os.unlink(fname)

    @unittest.skipUnless(HAS_Z3, "z3py not installed")
    def test_differential_lia_against_z3(self):
        rng = random.Random(20261224)
        for trial in range(30):
            hc = helix.Context()
            hx_x, hx_y = helix.Ints("x y", ctx=hc)
            z3_x, z3_y = z3.Ints("x y")
            ho = helix.Optimize(ctx=hc)
            zo = z3.Optimize()
            is_box = (trial % 3 == 1)
            if is_box:
                ho.set(priority="box")
                zo.set(priority="box")
            hx_cs, z3_cs = [], []
            for _ in range(rng.randint(2, 5)):
                a = rng.randint(-3, 3)
                b = rng.randint(-3, 3)
                if a == 0 and b == 0:
                    a = 1
                rhs = rng.randint(-12, 12)
                op = rng.choice(["<=", "<", ">=", ">"])
                if op == "<=":
                    hct, zct = (a * hx_x + b * hx_y <= rhs), (a * z3_x + b * z3_y <= rhs)
                elif op == "<":
                    hct, zct = (a * hx_x + b * hx_y < rhs), (a * z3_x + b * z3_y < rhs)
                elif op == ">=":
                    hct, zct = (a * hx_x + b * hx_y >= rhs), (a * z3_x + b * z3_y >= rhs)
                else:
                    hct, zct = (a * hx_x + b * hx_y > rhs), (a * z3_x + b * z3_y > rhs)
                if rng.random() < 0.2:
                    rhs2 = rng.randint(-10, 10)
                    hct = helix.Or(hct, hx_x == rhs2)
                    zct = z3.Or(zct, z3_x == rhs2)
                hx_cs.append(hct)
                z3_cs.append(zct)
            ho.add(*hx_cs)
            zo.add(*z3_cs)

            nobj = 2 if trial % 3 in (1, 2) else 1
            hh, zh, dirs, zobjs = [], [], [], []
            for i in range(nobj):
                c1 = rng.randint(-2, 2)
                c2 = rng.randint(-2, 2)
                if c1 == 0 and c2 == 0:
                    c1 = 1
                is_max = rng.choice([True, False])
                dirs.append(is_max)
                hobj = c1 * hx_x + c2 * hx_y
                zobj = c1 * z3_x + c2 * z3_y
                zobjs.append(zobj)
                hh.append(ho.maximize(hobj) if is_max else ho.minimize(hobj))
                zh.append(zo.maximize(zobj) if is_max else zo.minimize(zobj))

            hr, zr = ho.check(), zo.check()
            self.assertEqual(str(hr), str(zr), f"LIA trial {trial} status mismatch: helix={hr} z3={zr}")
            if hr == helix.sat:
                for i in range(nobj):
                    hv = _val_tuple_from_helix(ho.upper_values(hh[i]) if dirs[i] else ho.lower_values(hh[i]))
                    zv_lo = _val_tuple_from_z3(zo.lower_values(zh[i]))
                    zv_hi = _val_tuple_from_z3(zo.upper_values(zh[i]))
                    # Only compare directly when Z3 actually closed lower == upper (Z3 leaves
                    # subsequent lex objectives at [-oo, +oo] if an earlier objective is unbounded).
                    if zv_lo == zv_hi:
                        self.assertEqual(hv, zv_hi, f"LIA trial {trial} obj {i} mismatch: helix={hv} z3={zv_hi}")
                    elif is_box or i == 0:
                        self.fail(f"Z3 left obj {i} unclosed: {zv_lo}..{zv_hi}")
                m = ho.model()
                chk = helix.Solver(ctx=hc)
                chk.add(*hx_cs, hx_x == m[hx_x], hx_y == m[hx_y])
                self.assertEqual(chk.check(), helix.sat, f"LIA trial {trial} invalid model")

    @unittest.skipUnless(HAS_Z3, "z3py not installed")
    def test_differential_lra_against_z3(self):
        rng = random.Random(20261225)
        for trial in range(30):
            hc = helix.Context()
            hx_x, hx_y = helix.Reals("x y", ctx=hc)
            z3_x, z3_y = z3.Reals("x y")
            ho = helix.Optimize(ctx=hc)
            zo = z3.Optimize()
            is_box = (trial % 2 == 1)
            if is_box:
                ho.set(priority="box")
                zo.set(priority="box")
            hx_cs, z3_cs = [], []
            for _ in range(rng.randint(2, 5)):
                a = rng.randint(-3, 3)
                b = rng.randint(-3, 3)
                if a == 0 and b == 0:
                    a = 1
                rhs = rng.randint(-10, 10)
                op = rng.choice(["<=", "<", ">=", ">", "!="])
                if op == "<=":
                    hct, zct = (a * hx_x + b * hx_y <= rhs), (a * z3_x + b * z3_y <= rhs)
                elif op == "<":
                    hct, zct = (a * hx_x + b * hx_y < rhs), (a * z3_x + b * z3_y < rhs)
                elif op == ">=":
                    hct, zct = (a * hx_x + b * hx_y >= rhs), (a * z3_x + b * z3_y >= rhs)
                elif op == ">":
                    hct, zct = (a * hx_x + b * hx_y > rhs), (a * z3_x + b * z3_y > rhs)
                else:
                    hct, zct = (a * hx_x + b * hx_y != rhs), (a * z3_x + b * z3_y != rhs)
                hx_cs.append(hct)
                z3_cs.append(zct)
            ho.add(*hx_cs)
            zo.add(*z3_cs)

            nobj = 2 if is_box else 1
            hh, zh, dirs, zobjs = [], [], [], []
            for _ in range(nobj):
                c1 = rng.randint(-2, 2)
                c2 = rng.randint(-2, 2)
                if c1 == 0 and c2 == 0:
                    c1 = 1
                is_max = rng.choice([True, False])
                dirs.append(is_max)
                hobj = c1 * hx_x + c2 * hx_y
                zobj = c1 * z3_x + c2 * z3_y
                zobjs.append(zobj)
                hh.append(ho.maximize(hobj) if is_max else ho.minimize(hobj))
                zh.append(zo.maximize(zobj) if is_max else zo.minimize(zobj))

            hr, zr = ho.check(), zo.check()
            self.assertEqual(str(hr), str(zr), f"LRA trial {trial} status mismatch")
            if hr == helix.sat:
                for i in range(nobj):
                    hv = _val_tuple_from_helix(ho.upper_values(hh[i]) if dirs[i] else ho.lower_values(hh[i]))
                    zv = _val_tuple_from_z3(zo.upper_values(zh[i]) if dirs[i] else zo.lower_values(zh[i]))
                    if hv != zv:
                        # Z3's optsmt sometimes reports a feasible interior point (e.g. +1/3 or
                        # -1e-74) instead of the exact symbolic supremum/infimum b +- epsilon.
                        # Independently certify BOTH soundness and exact tightness of Helix's bound
                        # using Z3's decision solver!
                        if hv[0] == 0 and hv[2] != 0:
                            z_tight = z3.Solver()
                            z_near = z3.Solver()
                            z_tight.add(*z3_cs)
                            z_near.add(*z3_cs)
                            b_rat = z3.Q(hv[1].numerator, hv[1].denominator)
                            eps_probe = z3.Q(1, 1000000)
                            if dirs[i]:
                                z_tight.add(zobjs[i] >= b_rat)
                                z_near.add(zobjs[i] > b_rat - eps_probe)
                            else:
                                z_tight.add(zobjs[i] <= b_rat)
                                z_near.add(zobjs[i] < b_rat + eps_probe)
                            self.assertEqual(z_tight.check(), z3.unsat, f"LRA trial {trial} obj {i}: bound {hv} not tight")
                            self.assertEqual(z_near.check(), z3.sat, f"LRA trial {trial} obj {i}: bound {hv} not supremum/infimum")
                        else:
                            self.fail(f"LRA trial {trial} obj {i} mismatch: helix={hv} z3={zv}")
                m = ho.model()
                chk = helix.Solver(ctx=hc)
                chk.add(*hx_cs, hx_x == m[hx_x], hx_y == m[hx_y])
                self.assertEqual(chk.check(), helix.sat, f"LRA trial {trial} invalid model")

    @unittest.skipUnless(HAS_Z3, "z3py not installed")
    def test_differential_bv_against_z3(self):
        rng = random.Random(20261226)
        for trial in range(20):
            w = 4 if trial < 12 else 8
            mask = (1 << w) - 1
            hx_a, hx_b = helix.BitVecs("a b", w)
            z3_a, z3_b = z3.BitVecs("a b", w)
            ho = helix.Optimize()
            zo = z3.Optimize()
            k1 = rng.randint(1, mask)
            k2 = rng.randint(0, mask)
            ho.add(helix.ULE(hx_a, k1), hx_a + hx_b == k2, hx_a != k1)
            zo.add(z3.ULE(z3_a, k1), z3_a + z3_b == k2, z3_a != k1)
            is_max = rng.choice([True, False])
            hobj = hx_a ^ hx_b
            zobj = z3_a ^ z3_b
            hh = ho.maximize(hobj) if is_max else ho.minimize(hobj)
            zh = zo.maximize(zobj) if is_max else zo.minimize(zobj)
            hr, zr = ho.check(), zo.check()
            self.assertEqual(str(hr), str(zr), f"BV trial {trial} status mismatch")
            if hr == helix.sat:
                self.assertEqual(hh.value().as_long(), zh.value().as_long(), f"BV trial {trial} value mismatch")

    @unittest.skipUnless(HAS_Z3, "z3py not installed")
    def test_differential_maxsmt_against_z3(self):
        rng = random.Random(20261227)
        for trial in range(30):
            n = rng.randint(4, 8)
            hx_vs = [helix.Bool(f"b{i}") for i in range(n)]
            z3_vs = [z3.Bool(f"b{i}") for i in range(n)]
            ho_m = helix.Optimize()
            ho_r = helix.Optimize()
            ho_l = helix.Optimize()
            ho_m.set(maxsat_engine="maxres")
            ho_r.set(maxsat_engine="rc2")
            ho_l.set(maxsat_engine="linear")
            zo = z3.Optimize()

            # Add random 2-SAT hard clauses.
            for _ in range(rng.randint(2, 7)):
                i, j = rng.sample(range(n), 2)
                si, sj = rng.choice([True, False]), rng.choice([True, False])
                hc = helix.Or(hx_vs[i] if si else helix.Not(hx_vs[i]), hx_vs[j] if sj else helix.Not(hx_vs[j]))
                zc = z3.Or(z3_vs[i] if si else z3.Not(z3_vs[i]), z3_vs[j] if sj else z3.Not(z3_vs[j]))
                ho_m.add(hc)
                ho_r.add(hc)
                ho_l.add(hc)
                zo.add(zc)

            # Add random weighted soft literals.
            weights = []
            for i in range(n):
                w = rng.randint(1, 9)
                pos = rng.choice([True, False])
                weights.append((i, pos, w))
                hf = hx_vs[i] if pos else helix.Not(hx_vs[i])
                zf = z3_vs[i] if pos else z3.Not(z3_vs[i])
                hm = ho_m.add_soft(hf, w)
                hr_s = ho_r.add_soft(hf, w)
                hl = ho_l.add_soft(hf, w)
                zh = zo.add_soft(zf, w)

            rm, rr, rl, rz = ho_m.check(), ho_r.check(), ho_l.check(), zo.check()
            self.assertEqual(str(rm), str(rz), f"MaxSMT maxres trial {trial} status mismatch")
            self.assertEqual(str(rr), str(rz), f"MaxSMT rc2 trial {trial} status mismatch")
            self.assertEqual(str(rl), str(rz), f"MaxSMT linear trial {trial} status mismatch")
            if rz == z3.sat:
                cm = hm.value().as_long()
                cr = hr_s.value().as_long()
                cl = hl.value().as_long()
                cz = zh.value().as_long()
                self.assertEqual(cm, cz, f"MaxSMT maxres trial {trial}: helix={cm} z3={cz}")
                self.assertEqual(cr, cz, f"MaxSMT rc2 trial {trial}: helix={cr} z3={cz}")
                self.assertEqual(cl, cz, f"MaxSMT linear trial {trial}: helix={cl} z3={cz}")
                # Double-check model penalty matches optimal cost.
                for name, o in (("maxres", ho_m), ("rc2", ho_r), ("linear", ho_l)):
                    m = o.model()
                    pen = sum(
                        w for (i, pos, w) in weights
                        if helix.is_true(m[hx_vs[i]]) != pos
                    )
                    self.assertEqual(pen, cz, f"MaxSMT {name} trial {trial} model penalty={pen} != {cz}")

    @unittest.skipUnless(HAS_Z3, "z3py not installed")
    def test_differential_symba_box_against_basic_and_z3(self):
        rng = random.Random(20261228)
        for trial in range(25):
            hc = helix.Context()
            is_real = (trial % 2 == 0)
            hx_x, hx_y = (helix.Reals if is_real else helix.Ints)("x y", ctx=hc)
            z3_x, z3_y = (z3.Reals if is_real else z3.Ints)("x y")
            ho_s = helix.Optimize(ctx=hc)
            ho_b = helix.Optimize(ctx=hc)
            ho_s.set(priority="box", optsmt_engine="symba")
            ho_b.set(priority="box", optsmt_engine="basic")
            zo = z3.Optimize()
            zo.set(priority="box")
            hx_cs, z3_cs = [], []
            for _ in range(rng.randint(2, 5)):
                a, b = rng.randint(-3, 3), rng.randint(-3, 3)
                if a == 0 and b == 0:
                    a = 1
                rhs = rng.randint(-10, 10)
                op = rng.choice(["<=", "<", ">=", ">"] + (["!="] if is_real else []))
                if op == "<=":
                    hct, zct = (a * hx_x + b * hx_y <= rhs), (a * z3_x + b * z3_y <= rhs)
                elif op == "<":
                    hct, zct = (a * hx_x + b * hx_y < rhs), (a * z3_x + b * z3_y < rhs)
                elif op == ">=":
                    hct, zct = (a * hx_x + b * hx_y >= rhs), (a * z3_x + b * z3_y >= rhs)
                elif op == ">":
                    hct, zct = (a * hx_x + b * hx_y > rhs), (a * z3_x + b * z3_y > rhs)
                else:
                    hct, zct = (a * hx_x + b * hx_y != rhs), (a * z3_x + b * z3_y != rhs)
                hx_cs.append(hct)
                z3_cs.append(zct)
            ho_s.add(*hx_cs)
            ho_b.add(*hx_cs)
            zo.add(*z3_cs)

            hs, hb, dirs = [], [], []
            for _ in range(3):
                c1, c2 = rng.randint(-2, 2), rng.randint(-2, 2)
                if c1 == 0 and c2 == 0:
                    c1 = 1
                is_max = rng.choice([True, False])
                dirs.append(is_max)
                hobj = c1 * hx_x + c2 * hx_y
                hs.append(ho_s.maximize(hobj) if is_max else ho_s.minimize(hobj))
                hb.append(ho_b.maximize(hobj) if is_max else ho_b.minimize(hobj))

            rs, rb, rz = ho_s.check(), ho_b.check(), zo.check()
            self.assertEqual(str(rs), str(rb), f"Symba trial {trial} status vs basic")
            self.assertEqual(str(rs), str(rz), f"Symba trial {trial} status vs z3")
            if rs == helix.sat:
                for i in range(3):
                    vs = _val_tuple_from_helix(ho_s.upper_values(hs[i]) if dirs[i] else ho_s.lower_values(hs[i]))
                    vb = _val_tuple_from_helix(ho_b.upper_values(hb[i]) if dirs[i] else ho_b.lower_values(hb[i]))
                    self.assertEqual(vs, vb, f"Symba trial {trial} obj {i}: symba={vs} basic={vb}")

    @unittest.skipUnless(HAS_Z3, "z3py not installed")
    def test_differential_pareto_against_z3(self):
        hx_p, hx_q = helix.Ints("p q")
        z3_p, z3_q = z3.Ints("p q")
        ho = helix.Optimize()
        zo = z3.Optimize()
        ho.set(priority="pareto")
        zo.set(priority="pareto")
        ho.add(hx_p >= 0, hx_q >= 0, hx_p <= 4, hx_q <= 4, 2 * hx_p + hx_q <= 6)
        zo.add(z3_p >= 0, z3_q >= 0, z3_p <= 4, z3_q <= 4, 2 * z3_p + z3_q <= 6)
        ho.maximize(hx_p)
        ho.maximize(hx_q)
        zo.maximize(z3_p)
        zo.maximize(z3_q)
        h_pts = set()
        while ho.check() == helix.sat:
            m = ho.model()
            h_pts.add((m[hx_p].as_long(), m[hx_q].as_long()))
        z_pts = set()
        while zo.check() == z3.sat:
            m = zo.model()
            z_pts.add((m[z3_p].as_long(), m[z3_q].as_long()))
        self.assertEqual(h_pts, z_pts)

        # BV Pareto.
        hb1, hb2 = helix.BitVecs("b1 b2", 3)
        zb1, zb2 = z3.BitVecs("b1 b2", 3)
        ho2 = helix.Optimize()
        zo2 = z3.Optimize()
        ho2.set(priority="pareto")
        zo2.set(priority="pareto")
        ho2.add(helix.ULE(hb1 + hb2, 4), helix.ULE(hb1, 3), helix.ULE(hb2, 3))
        zo2.add(z3.ULE(zb1 + zb2, 4), z3.ULE(zb1, 3), z3.ULE(zb2, 3))
        ho2.maximize(hb1)
        ho2.minimize(hb2)
        zo2.maximize(zb1)
        zo2.minimize(zb2)
        hp2, zp2 = set(), set()
        while ho2.check() == helix.sat:
            m = ho2.model()
            hp2.add((m[hb1].as_long(), m[hb2].as_long()))
        while zo2.check() == z3.sat:
            m = zo2.model()
            zp2.add((m[zb1].as_long(), m[zb2].as_long()))
        self.assertEqual(hp2, zp2)

    def test_param_validation_and_from_string_redecl(self):
        # 1. Invalid enum parameter values must raise HelixException without mutating prior params.
        ho = helix.Optimize()
        ho.set(priority="box", maxsat_engine="rc2", optsmt_engine="symba")
        for kw in (
            {"priority": "nope"},
            {"maxsat_engine": "nope"},
            {"optsmt_engine": "nope"},
        ):
            with self.assertRaises(helix.HelixException):
                ho.set(**kw)
        # Prior valid settings still work (case-insensitive normalization also accepted).
        ho.set(priority="BOX", maxsat_engine="RC2", optsmt_engine="SYMBA")
        x = helix.Int("pv_x")
        ho.add(x >= 0, x <= 5)
        hx = ho.maximize(x)
        self.assertEqual(ho.check(), helix.sat)
        self.assertEqual(ho.upper(hx).as_long(), 5)

        # 2. Re-declaring the same symbol/sort across separate Optimize.from_string calls in one Context.
        c = helix.Context()
        o1 = helix.Optimize(ctx=c)
        o1.from_string("(declare-sort S 0)\n(declare-const qx Real)\n(assert (and (>= qx 0) (<= qx 4)))\n(maximize qx)\n")
        self.assertEqual(o1.check(), helix.sat)
        self.assertEqual(helix.OptimizeObjective(o1, 0, True).value().as_long(), 4)

        o2 = helix.Optimize(ctx=c)
        o2.from_string("(declare-sort S 0)\n(declare-const qx Real)\n(assert (and (>= qx 1) (<= qx 6)))\n(maximize qx)\n")
        self.assertEqual(o2.check(), helix.sat)
        self.assertEqual(helix.OptimizeObjective(o2, 0, True).value().as_long(), 6)

        # Duplicate declaration within the same script must still fail with parser detail.
        o3 = helix.Optimize(ctx=c)
        with self.assertRaises(helix.HelixException) as cm_dup:
            o3.from_string("(declare-const dy Int)\n(declare-const dy Int)\n")
        self.assertIn("already declared", str(cm_dup.exception))

        # Conflicting sort against an existing declaration in Context must fail with detail.
        o4 = helix.Optimize(ctx=c)
        with self.assertRaises(helix.HelixException) as cm_sort:
            o4.from_string("(declare-const qx Int)\n(assert (>= qx 0))\n")
        self.assertIn("already declared", str(cm_sort.exception))

        # 3. Re-declaring identical define-fun (even alpha-renamed) and declare-datatypes across
        #    separate Optimize instances in one Context succeeds, while conflicting defs fail.
        od1 = helix.Optimize(ctx=c)
        od1.from_string(
            "(define-fun dff ((t Int)) Int (+ t 1))\n"
            "(declare-const da Int)\n(assert (<= da 3))\n(maximize (dff da))\n"
        )
        self.assertEqual(od1.check(), helix.sat)
        self.assertEqual(helix.OptimizeObjective(od1, 0, True).value().as_long(), 4)

        od2 = helix.Optimize(ctx=c)
        od2.from_string(
            "(define-fun dff ((u Int)) Int (+ u 1))\n"
            "(declare-const db Int)\n(assert (<= db 5))\n(maximize (dff db))\n"
        )
        self.assertEqual(od2.check(), helix.sat)
        self.assertEqual(helix.OptimizeObjective(od2, 0, True).value().as_long(), 6)

        od_bad = helix.Optimize(ctx=c)
        with self.assertRaises(helix.HelixException) as cm_def:
            od_bad.from_string("(define-fun dff ((t Int)) Int (+ t 2))\n")
        self.assertIn("already declared", str(cm_def.exception))

        dt1 = helix.Optimize(ctx=c)
        dt1.from_string(
            "(declare-datatypes ((Box 0)) (((mkb (val Int)))))\n"
            "(declare-const b1 Box)\n(assert (<= (val b1) 3))\n(maximize (val b1))\n"
        )
        self.assertEqual(dt1.check(), helix.sat)
        self.assertEqual(helix.OptimizeObjective(dt1, 0, True).value().as_long(), 3)

        dt2 = helix.Optimize(ctx=c)
        dt2.from_string(
            "(declare-datatypes ((Box 0)) (((mkb (val Int)))))\n"
            "(declare-const b2 Box)\n(assert (<= (val b2) 5))\n(maximize (val b2))\n"
        )
        self.assertEqual(dt2.check(), helix.sat)
        self.assertEqual(helix.OptimizeObjective(dt2, 0, True).value().as_long(), 5)

        dt_bad = helix.Optimize(ctx=c)
        with self.assertRaises(helix.HelixException) as cm_dt:
            dt_bad.from_string("(declare-datatypes ((Box 0)) (((mkb (val Real)))))\n")
        self.assertIn("already declared", str(cm_dt.exception))

        # Parameterized datatype re-declaration with alpha-renamed type parameter.
        pd1 = helix.Optimize(ctx=c)
        pd1.from_string(
            "(declare-datatype Wrap (par (A) ((mkw (item A)))))\n"
            "(declare-const w1 (Wrap Int))\n(assert (<= (item w1) 2))\n(maximize (item w1))\n"
        )
        self.assertEqual(pd1.check(), helix.sat)
        pd2 = helix.Optimize(ctx=c)
        pd2.from_string(
            "(declare-datatype Wrap (par (T) ((mkw (item T)))))\n"
            "(declare-const w2 (Wrap Int))\n(assert (<= (item w2) 8))\n(maximize (item w2))\n"
        )
        self.assertEqual(pd2.check(), helix.sat)
        self.assertEqual(helix.OptimizeObjective(pd2, 0, True).value().as_long(), 8)

    def test_gap_closure_engines_formats_box_and_on_model(self):
        # 1. All 7 MaxSAT engines x enable_sat + LNS + SLS + PB constraints & PB model eval.
        engines = ("maxres", "rc2", "linear", "maxresw", "pd-maxres", "maxres-bin", "rc2bin")
        for eng in engines:
            for esat in (True, False):
                c = helix.Context()
                bs = [helix.Bool(f"pb{i}", c) for i in range(4)]
                o = helix.Optimize(ctx=c)
                o.set(maxsat_engine=eng, enable_sat=esat, enable_lns=True, lns_conflicts=100, enable_sls=esat)
                pbc = helix.PbLe([(bs[0], 3), (bs[1], 2), (bs[2], 2), (bs[3], 1)], 4)
                o.add(pbc)
                o.add(helix.AtLeast(*bs, 2))
                hs = o.add_soft(bs[0], 5)
                o.add_soft(bs[1], 4)
                o.add_soft(bs[2], 3)
                o.add_soft(bs[3], 2)
                self.assertEqual(o.check(), helix.sat, f"PB MaxSAT failed for {eng}/{esat}")
                # Best: b0=1 (w=3) + b3=1 (w=1) = 4 <= 4, count=2 -> violates b1(4)+b2(3)=7;
                # or b1=1(2) + b2=1(2) = 4 <= 4, count=2 -> violates b0(5)+b3(2)=7! Both have cost 7!
                self.assertEqual(hs.upper().as_long(), 7, f"PB MaxSAT cost mismatch {eng}/{esat}")
                m = o.model()
                self.assertTrue(helix.is_true(m.eval(pbc, True)))

        # 2. from_string auto-detecting WCNF, nonlinear OPB, CPLEX LP, and SMT2 set-option.
        c = helix.Context()
        ow = helix.Optimize(ctx=c)
        ow.from_string("h 1 2 0\nh -1 -2 0\n5 1 0\n3 2 0\n")
        self.assertEqual(ow.check(), helix.sat)
        self.assertEqual(helix.OptimizeObjective(ow, 0, False).upper().as_long(), 3)

        c2 = helix.Context()
        oo = helix.Optimize(ctx=c2)
        oo.from_string("min: -5 x1 x2 +3 ~x2 x3 +2 x1 ;\n+2 x1 x2 +1 x3 >= 2 ;\n+1 x1 +1 x2 +1 x3 <= 2 ;\n")
        self.assertEqual(oo.check(), helix.sat)
        self.assertEqual(helix.OptimizeObjective(oo, 0, False).lower().as_long(), -3)

        c3 = helix.Context()
        olp = helix.Optimize(ctx=c3)
        olp.from_string(
            "Maximize\n 3 x + 2 y - z\nSubject To\n x + y <= 10\n b = 1 -> x <= 4\n b = 0 -> y <= 3\n z >= -2\n"
            "Bounds\n -inf <= z <= 5\n x <= 8\nGenerals\n x\nBinary\n b\nEnd\n"
        )
        self.assertEqual(olp.check(), helix.sat)
        self.assertEqual(helix.OptimizeObjective(olp, 0, True).upper().as_long(), 30)

        # 3. box_model + cross-check iteration (basic & symba) and (set-option :opt.priority box)
        for eng in ("basic", "symba"):
            cb = helix.Context()
            x, y = helix.Int("x", cb), helix.Int("y", cb)
            ob = helix.Optimize(ctx=cb)
            ob.set(priority="box", optsmt_engine=eng)
            ob.add(x >= 0, y >= 0, x + y <= 9)
            hx = ob.maximize(x)
            hy = ob.maximize(y)
            self.assertEqual(ob.check(), helix.sat)
            self.assertEqual(ob.box_model(hx).eval(x, True).as_long(), 9)
            self.assertEqual(ob.box_model(hy).eval(y, True).as_long(), 9)
            self.assertEqual(ob.model().eval(x, True).as_long(), 9)
            self.assertEqual(ob.check(), helix.sat)
            self.assertEqual(ob.model().eval(y, True).as_long(), 9)
            self.assertEqual(ob.check(), helix.unsat)

        # 4. lex_after_unbounded (Int, BV, MaxSMT)
        cu = helix.Context()
        ux = helix.Int("ux", cu)
        bv = helix.BitVec("bv", 4, cu)
        ou = helix.Optimize(ctx=cu)
        ou.add(helix.Or(helix.And(ux <= 10, bv == 15), helix.And(ux >= 0, helix.ULE(bv, 7))))
        hux = ou.maximize(ux)
        hbv = ou.maximize(bv)
        self.assertEqual(ou.check(), helix.sat)
        self.assertEqual(str(hux.upper()), "oo")
        self.assertEqual(hbv.upper().as_long(), 7)

        # 5. set_on_model + dynamic add() (OMT cut, SAT->SMT fallback, clear callback)
        cm = helix.Context()
        mx = helix.Int("mx", cm)
        om = helix.Optimize(ctx=cm)
        om.add(mx >= 0, mx <= 10)
        hmx = om.maximize(mx)
        cb_vals = []

        def on_m(m):
            v = m.eval(mx, True).as_long()
            cb_vals.append(v)
            if v >= 7:
                om.add(mx <= 6)

        om.set_on_model(on_m)
        self.assertEqual(om.check(), helix.sat)
        self.assertTrue(len(cb_vals) >= 1)
        self.assertEqual(hmx.upper().as_long(), 6)
        om.set_on_model(None)

        # Pure prop MaxSAT callback injecting non-propositional Int constraint (SMT fallback)
        cs = helix.Context()
        sa, sb = helix.Bool("sa", cs), helix.Bool("sb", cs)
        sk = helix.Int("sk", cs)
        osat = helix.Optimize(ctx=cs)
        osat.add(helix.Or(sa, sb))
        hsa = osat.add_soft(sa, 5)
        osat.add_soft(sb, 3)

        def on_sat_m(m):
            if helix.is_true(m.eval(sa, True)) and helix.is_true(m.eval(sb, True)):
                osat.add(helix.Implies(helix.And(sa, sb), sk > sk))

        osat.set_on_model(on_sat_m)
        self.assertEqual(osat.check(), helix.sat)
        self.assertEqual(hsa.upper().as_long(), 3)
        osat.set_on_model(None)

        # 6. Regression tests: linear+on_model, self-clearing callback, box+on_model,
        #    box->lex->box switch, LP colons, from_file formats, lex_after_unbounded (+oo/-oo/eps)
        for esat in (True, False):
            cl = helix.Context()
            ol = helix.Optimize(ctx=cl)
            ol.set(maxsat_engine="linear", enable_sat=esat)
            hv = helix.Bool("hv", cl)
            xs = [helix.Bool(f"lx{i}", cl) for i in range(6)]
            ol.add(helix.Not(helix.And(*xs)))
            hl = None
            for i, x in enumerate(xs):
                hl = ol.add_soft(x, 1 << i)
            ol.add_soft(helix.Not(hv), 1000)
            st = {"n": 0, "cut": False}

            def on_lin(m, st=st, ol=ol, hv=hv):
                if not helix.is_true(m.eval(hv, True)):
                    st["n"] += 1
                    if st["n"] == 2 and not st["cut"]:
                        ol.add(hv)
                        st["cut"] = True

            ol.set_on_model(on_lin)
            self.assertEqual(ol.check(), helix.sat)
            self.assertTrue(st["cut"])
            self.assertEqual(hl.upper().as_long(), 1001)

            # Self-clearing callback from inside callback
            cc = helix.Context()
            oc = helix.Optimize(ctx=cc)
            oc.set(enable_sat=esat)
            ca, cb_v = helix.Bool("ca", cc), helix.Bool("cb", cc)
            oc.add(helix.Or(helix.Not(ca), helix.Not(cb_v)))
            oc.add_soft(ca, 3)
            oc.add_soft(cb_v, 5)
            oc.set_on_model(lambda m, oc=oc: oc.set_on_model(None))
            self.assertEqual(oc.check(), helix.sat)

        # box + on_model invalidating earlier objective (basic & symba) + box->lex->box switch
        for eng in ("basic", "symba"):
            cb2 = helix.Context()
            bx, by = helix.Int("bx", cb2), helix.Int("by", cb2)
            ob2 = helix.Optimize(ctx=cb2)
            ob2.set(priority="box", optsmt_engine=eng)
            ob2.add(bx >= 0, bx <= 10, by >= 0, by <= 10)
            hbx, hby = ob2.maximize(bx), ob2.maximize(by)
            cut_b = [False]

            def on_box(m, cut_b=cut_b, ob2=ob2, bx=bx, by=by):
                if not cut_b[0] and m.eval(by, True).as_long() >= 5:
                    cut_b[0] = True
                    ob2.add(bx <= 2)

            ob2.set_on_model(on_box)
            self.assertEqual(ob2.check(), helix.sat)
            self.assertTrue(cut_b[0])
            self.assertEqual(hbx.upper().as_long(), 2)
            self.assertEqual(ob2.box_model(hbx).eval(bx, True).as_long(), 2)
            ob2.set_on_model(None)
            ob2.set(priority="lex")
            self.assertEqual(ob2.check(), helix.sat)
            ob2.set(priority="box")
            self.assertEqual(ob2.check(), helix.sat)
            self.assertEqual(ob2.model().eval(bx, True).as_long(), 2)

        # from_file auto-detection (.wcnf, .opb, .lp) + LP section colons
        for ext, txt, is_max, expect in [
            (".wcnf", "p wcnf 2 3 10\n10 1 2 0\n3 -1 0\n5 -2 0\n", False, 3),
            (".opb", "min: +3 x1 +5 x2 ;\n+1 x1 +1 x2 >= 1 ;\n", False, 3),
            (".lp", "Minimize:\n 2 x + 3 y\nSubject To:\n x + y >= 4\nBounds:\n x >= 1\n y >= 1\nEnd\n", False, 9),
        ]:
            with tempfile.NamedTemporaryFile("w", suffix=ext, delete=False) as tf:
                tf.write(txt)
                fp = tf.name
            try:
                cf = helix.Context()
                of = helix.Optimize(ctx=cf)
                of.from_file(fp)
                self.assertEqual(of.check(), helix.sat)
                val = helix.OptimizeObjective(of, 0, is_max).upper() if ext == ".wcnf" else helix.OptimizeObjective(of, 0, is_max).value()
                self.assertEqual(val.as_long(), expect)
            finally:
                os.unlink(fp)

        # Invalid sat_solver rejected cleanly
        ce = helix.Context()
        oe = helix.Optimize(ctx=ce)
        with self.assertRaises(helix.HelixException):
            oe.set(sat_solver="nonexistent_backend")

    def test_on_model_callback_lifetime_and_reentrancy(self):
        # 1. Self-clearing callback with gc.collect() inside callback (MaxSAT SAT & SMT)
        for esat in (True, False):
            for _ in range(10):
                c = helix.Context()
                o = helix.Optimize(ctx=c)
                o.set(enable_sat=esat)
                a, b = helix.Bool("a", c), helix.Bool("b", c)
                o.add(helix.Or(helix.Not(a), helix.Not(b)))
                o.add_soft(a, 3)
                o.add_soft(b, 5)
                seen = []

                def on_clear(m, o=o, a=a, seen=seen):
                    o.set_on_model(None)
                    gc.collect()
                    # Model must remain valid even after clearing callback + GC.
                    seen.append(helix.is_true(m.eval(a, True)))

                o.set_on_model(on_clear)
                self.assertEqual(o.check(), helix.sat)
                self.assertEqual(len(seen), 1)

        # 2. Self-replacing callback (cb1 -> cb2 -> None) with gc.collect() inside callbacks
        c = helix.Context()
        x = helix.Int("x", c)
        o = helix.Optimize(ctx=c)
        o.add(x >= 0, x <= 10)
        hx = o.maximize(x)
        events = []

        def cb2(m):
            o.set_on_model(None)
            gc.collect()
            v = m.eval(x, True).as_long()
            events.append(("cb2", v))
            o.add(x != v)

        def cb1(m):
            o.set_on_model(cb2)
            gc.collect()
            v = m.eval(x, True).as_long()
            events.append(("cb1", v))
            o.add(x != v)

        o.set_on_model(cb1)
        self.assertEqual(o.check(), helix.sat)
        self.assertEqual([tag for tag, _ in events], ["cb1", "cb2"])
        self.assertNotEqual(events[0][1], events[1][1])
        final_val = o.model().eval(x, True).as_long()
        self.assertNotIn(final_val, {events[0][1], events[1][1]})
        self.assertEqual(hx.upper().as_long(), final_val)

        # 3. Nested Optimize callbacks with self-clearing and gc.collect()
        cn = helix.Context()
        nx = helix.Int("nx", cn)
        outer = helix.Optimize(ctx=cn)
        outer.add(nx >= 0, nx <= 5)
        outer.maximize(nx)
        nested_hits = []

        def outer_cb(m):
            ci = helix.Context()
            iy = helix.Int("iy", ci)
            inner = helix.Optimize(ctx=ci)
            inner.add(iy >= 0, iy <= 4)
            inner.maximize(iy)

            def inner_cb(im):
                inner.set_on_model(None)
                gc.collect()
                nested_hits.append(("inner", im.eval(iy, True).as_long()))

            inner.set_on_model(inner_cb)
            self.assertEqual(inner.check(), helix.sat)
            outer.set_on_model(None)
            gc.collect()
            nested_hits.append(("outer", m.eval(nx, True).as_long()))

        outer.set_on_model(outer_cb)
        self.assertEqual(outer.check(), helix.sat)
        self.assertEqual([t for t, _ in nested_hits], ["inner", "outer"])

        # 4. No reference cycles on Optimize and no leaked registry entries
        gc.collect()
        base_reg_len = len(helix.helix._OPT_ON_MODEL_REGISTRY)
        was_enabled = gc.isenabled()
        gc.disable()
        try:
            # Non-capturing callback: Optimize must be freed immediately without GC.
            c_nc = helix.Context()
            o_nc = helix.Optimize(ctx=c_nc)
            ref_nc = weakref.ref(o_nc)
            o_nc.set_on_model(lambda m: None)
            self.assertEqual(len(helix.helix._OPT_ON_MODEL_REGISTRY), base_reg_len + 1)
            del o_nc
            self.assertIsNone(ref_nc())
            self.assertEqual(len(helix.helix._OPT_ON_MODEL_REGISTRY), base_reg_len)

            # Capturing callback cleared via set_on_model(None): cycle broken immediately.
            c_cap = helix.Context()
            o_cap = helix.Optimize(ctx=c_cap)
            ref_cap = weakref.ref(o_cap)
            o_cap.set_on_model(lambda m, o=o_cap: o.set_on_model(None))
            o_cap.set_on_model(None)
            del o_cap
            self.assertIsNone(ref_cap())
            self.assertEqual(len(helix.helix._OPT_ON_MODEL_REGISTRY), base_reg_len)
        finally:
            if was_enabled:
                gc.enable()

        # Capturing callback never explicitly cleared: cyclic GC still tears down cleanly.
        c_cyc = helix.Context()
        o_cyc = helix.Optimize(ctx=c_cyc)
        ref_cyc = weakref.ref(o_cyc)
        o_cyc.set_on_model(lambda m, o=o_cyc: None)
        del c_cyc
        del o_cyc
        gc.collect()
        self.assertIsNone(ref_cyc())
        self.assertEqual(len(helix.helix._OPT_ON_MODEL_REGISTRY), base_reg_len)

        # 5. Clearing unset/repeated None, re-registering across checks, and rejecting non-callable
        ce = helix.Context()
        ex = helix.Int("ex", ce)
        oe = helix.Optimize(ctx=ce)
        oe.set_on_model(None)
        oe.set_on_model(None)
        oe.add(ex >= 0, ex <= 3)
        oe.maximize(ex)
        called1 = []
        oe.set_on_model(lambda m: called1.append(m.eval(ex, True).as_long()))
        with self.assertRaises(helix.HelixException):
            oe.set_on_model(123)
        self.assertEqual(oe.check(), helix.sat)
        self.assertGreaterEqual(len(called1), 1)
        oe.set_on_model(None)
        n1 = len(called1)
        self.assertEqual(oe.check(), helix.sat)
        self.assertEqual(len(called1), n1)
        called2 = []
        oe.set_on_model(lambda m: called2.append(m.eval(ex, True).as_long()))
        self.assertEqual(oe.check(), helix.sat)
        self.assertGreaterEqual(len(called2), 1)
        oe.set_on_model(None)

        # 6. Ordering & rollback: C unregister runs before dropping Python state, and errors roll back
        co = helix.Context()
        oo = helix.Optimize(ctx=co)
        oo.set_on_model(lambda m: None)
        orig_reg = helix.helix.Helix_optimize_register_model_eh
        observed = []

        def spy_reg(c_ref, o_ref, m_ref, uctx, cb):
            if cb is None:
                observed.append(
                    (
                        oo._on_model_state is not None,
                        oo._on_model_token in helix.helix._OPT_ON_MODEL_REGISTRY,
                    )
                )
            return orig_reg(c_ref, o_ref, m_ref, uctx, cb)

        try:
            helix.helix.Helix_optimize_register_model_eh = spy_reg
            oo.set_on_model(None)
        finally:
            helix.helix.Helix_optimize_register_model_eh = orig_reg
        self.assertEqual(observed, [(True, True)])
        self.assertIsNone(oo._on_model_state)
        self.assertIsNone(oo._on_model_token)

        # Simulated C registration failure rolls back without leaking registry entries or losing state
        oo.set_on_model(lambda m: None)
        active_tok = oo._on_model_token
        active_state = oo._on_model_state
        reg_before = len(helix.helix._OPT_ON_MODEL_REGISTRY)

        def fail_reg(*args):
            raise helix.HelixException("injected register failure")

        try:
            helix.helix.Helix_optimize_register_model_eh = fail_reg
            with self.assertRaises(helix.HelixException):
                oo.set_on_model(lambda m: None)
            self.assertEqual(len(helix.helix._OPT_ON_MODEL_REGISTRY), reg_before)
            self.assertEqual(oo._on_model_token, active_tok)
            self.assertIs(oo._on_model_state, active_state)
            with self.assertRaises(helix.HelixException):
                oo.set_on_model(None)
            self.assertEqual(oo._on_model_token, active_tok)
            self.assertIs(oo._on_model_state, active_state)
        finally:
            helix.helix.Helix_optimize_register_model_eh = orig_reg
        oo.set_on_model(None)

        # 7. Exception raised inside self-clearing callback + gc.collect() returns cleanly
        unraisable = []
        old_hook = sys.unraisablehook
        sys.unraisablehook = lambda args: unraisable.append(args.exc_value)
        try:
            cx = helix.Context()
            xx = helix.Int("xx", cx)
            ox = helix.Optimize(ctx=cx)
            ox.add(xx >= 0, xx <= 5)
            ox.maximize(xx)

            def raising_cb(m):
                ox.set_on_model(None)
                gc.collect()
                raise RuntimeError("expected callback error")

            ox.set_on_model(raising_cb)
            self.assertEqual(ox.check(), helix.sat)
            self.assertEqual(len(unraisable), 1)
            self.assertIsInstance(unraisable[0], RuntimeError)
        finally:
            sys.unraisablehook = old_hook

        # 8. Saved ModelRef survives set_on_model(None) + gc.collect() + del Optimize
        cs = helix.Context()
        sx = helix.Int("sx", cs)
        osv = helix.Optimize(ctx=cs)
        osv.add(sx >= 0, sx <= 7)
        osv.maximize(sx)
        saved_models = []

        def save_cb(m):
            saved_models.append(m)
            osv.set_on_model(None)
            gc.collect()

        osv.set_on_model(save_cb)
        self.assertEqual(osv.check(), helix.sat)
        del osv
        gc.collect()
        self.assertEqual(len(saved_models), 1)
        sv = saved_models[0].eval(sx, True).as_long()
        self.assertGreaterEqual(sv, 0)
        self.assertLessEqual(sv, 7)

        # 9. Partial Optimize.__init__ and post-Context.__del__ cleanup
        err_buf = io.StringIO()
        with redirect_stderr(err_buf):
            o_partial = helix.Optimize.__new__(helix.Optimize)
            o_partial.ctx = helix.Context()
            del o_partial
            gc.collect()
        self.assertEqual(err_buf.getvalue(), "")

        gc.collect()
        reg_before_post = len(helix.helix._OPT_ON_MODEL_REGISTRY)
        c_dead = helix.Context()
        o_dead = helix.Optimize(ctx=c_dead)
        o_dead.set_on_model(lambda m: None)
        self.assertEqual(len(helix.helix._OPT_ON_MODEL_REGISTRY), reg_before_post + 1)
        c_dead.__del__()
        self.assertIsNone(c_dead.ref())
        o_dead.__del__()
        self.assertEqual(len(helix.helix._OPT_ON_MODEL_REGISTRY), reg_before_post)

        # 10. Pointer-width token wraparound skips 0 and dispatches cleanly
        saved_next = helix.helix._OPT_ON_MODEL_NEXT_TOKEN
        try:
            mask = helix.helix._OPT_ON_MODEL_PTR_MASK
            helix.helix._OPT_ON_MODEL_NEXT_TOKEN = mask
            for expected_tok in (mask, 1):
                cw = helix.Context()
                xw = helix.Int("xw", cw)
                ow = helix.Optimize(ctx=cw)
                ow.add(xw >= 0, xw <= 5)
                ow.maximize(xw)
                hits = []
                ow.set_on_model(lambda m, hits=hits, xw=xw: hits.append(m.eval(xw, True).as_long()))
                self.assertEqual(ow._on_model_token, expected_tok)
                self.assertEqual(ow.check(), helix.sat)
                self.assertGreaterEqual(len(hits), 1)
                ow.set_on_model(None)
        finally:
            helix.helix._OPT_ON_MODEL_NEXT_TOKEN = saved_next

        # 11. Concurrent GC finalization on another thread must not race with owner Context
        was_enabled2 = gc.isenabled()
        gc.disable()
        try:
            c_owner = helix.Context()
            o_live = helix.Optimize(ctx=c_owner)
            for _ in range(500):
                ot = helix.Optimize(ctx=c_owner)
                ot.set_on_model(lambda m, ot=ot: None)
                del ot
            barrier = threading.Barrier(2)
            clobbered = 0

            def gc_worker():
                barrier.wait()
                gc.collect()

            th = threading.Thread(target=gc_worker)
            th.start()
            barrier.wait()
            for _ in range(500):
                try:
                    o_live.set(priority="bogus_" + "x" * 64)
                    clobbered += 1
                except helix.HelixException as exc:
                    self.assertIn("Invalid priority", str(exc))
            th.join()
            self.assertEqual(clobbered, 0)
        finally:
            if was_enabled2:
                gc.enable()

        # 12. Multi-threaded concurrent set_on_model + check across independent Contexts
        mt_errors = []

        def mt_worker(tid):
            try:
                for _ in range(10):
                    tc = helix.Context()
                    tx = helix.Int("tx", tc)
                    to = helix.Optimize(ctx=tc)
                    to.add(tx >= 0, tx <= 8)
                    to.maximize(tx)
                    ev = []

                    def mt_cb2(m, to=to, tx=tx, ev=ev):
                        to.set_on_model(None)
                        ev.append(("cb2", m.eval(tx, True).as_long()))

                    def mt_cb1(m, to=to, tx=tx, ev=ev, mt_cb2=mt_cb2):
                        to.set_on_model(mt_cb2)
                        v = m.eval(tx, True).as_long()
                        ev.append(("cb1", v))
                        to.add(tx != v)

                    to.set_on_model(mt_cb1)
                    if to.check() != helix.sat:
                        raise AssertionError("expected sat")
                    if [t for t, _ in ev] != ["cb1", "cb2"]:
                        raise AssertionError(f"unexpected events: {ev}")
            except BaseException as exc:
                mt_errors.append((tid, exc))

        workers = [threading.Thread(target=mt_worker, args=(i,)) for i in range(6)]
        for w in workers:
            w.start()
        for w in workers:
            w.join()
        self.assertEqual(mt_errors, [])
        gc.collect()
        self.assertEqual(len(helix.helix._OPT_ON_MODEL_REGISTRY), base_reg_len)

    def test_z3_audit_regressions(self):
        # 1. All 7 MaxSAT engines with enable_sat=True + on_model dynamic cuts (no infinite loop)
        for eng in ("maxres", "rc2", "linear", "maxresw", "pd-maxres", "maxres-bin", "rc2bin"):
            ctx = helix.Context()
            ho = helix.Optimize(ctx=ctx)
            ho.set(maxsat_engine=eng, enable_sat=True, timeout=2000)
            p, q = helix.Bools("p q", ctx=ctx)
            h = ho.add_soft(p, 2)
            ho.add_soft(q, 3)

            def cb(m, ho=ho, p=p, q=q):
                if helix.is_true(m.eval(p, True)) and helix.is_true(m.eval(q, True)):
                    ho.add(helix.Not(helix.And(p, q)))

            ho.set_on_model(cb)
            self.assertEqual(ho.check(), helix.sat, f"engine={eng}")
            self.assertEqual(ho.lower(h).as_long(), 2, f"engine={eng}")

        # 2. 1-objective priority=box repeated check returns (sat, sat) matching Z3
        c_b1 = helix.Context()
        ob1 = helix.Optimize(ctx=c_b1)
        ob1.set(priority="box")
        x1 = helix.Int("x", ctx=c_b1)
        ob1.add(x1 >= 0, x1 <= 5)
        h1 = ob1.maximize(x1)
        self.assertEqual(ob1.check(), helix.sat)
        self.assertEqual(ob1.lower(h1).as_long(), 5)
        self.assertEqual(ob1.check(), helix.sat)
        self.assertEqual(ob1.lower(h1).as_long(), 5)

        # 3. optsmt_lex_after_unbounded=False leaves subsequent objectives unrestricted [-oo, +oo]
        c_lu = helix.Context()
        olu = helix.Optimize(ctx=c_lu)
        olu.set(optsmt_lex_after_unbounded=False)
        xl, yl = helix.Ints("x y", ctx=c_lu)
        olu.add(xl >= 0, yl >= 0, yl <= 10)
        hlx, hly = olu.maximize(xl), olu.maximize(yl)
        self.assertEqual(olu.check(), helix.sat)
        self.assertEqual(olu.lower_values(hlx)[0].as_long(), 1)
        self.assertEqual(olu.lower_values(hly)[0].as_long(), -1)
        self.assertEqual(olu.upper_values(hly)[0].as_long(), 1)

        # 4. Duplicate untracked + tracked assertion does not falsely blame track label in unsat_core
        c_dt = helix.Context()
        odt = helix.Optimize(ctx=c_dt)
        xd = helix.Int("x", ctx=c_dt)
        pd = helix.Bool("p1", ctx=c_dt)
        odt.add(xd >= 10)
        odt.assert_and_track(xd >= 10, pd)
        odt.add(xd <= 5)
        self.assertEqual(odt.check(), helix.unsat)
        self.assertEqual(len(odt.unsat_core()), 0)

        # 5. Stale objective bounds reset on SAT -> push -> UNSAT
        c_sb = helix.Context()
        osb = helix.Optimize(ctx=c_sb)
        xs = helix.Int("x", ctx=c_sb)
        osb.add(xs >= 0, xs <= 10)
        hsb = osb.maximize(xs)
        self.assertEqual(osb.check(), helix.sat)
        self.assertEqual(osb.upper(hsb).as_long(), 10)
        osb.push()
        osb.add(xs >= 20)
        self.assertEqual(osb.check(), helix.unsat)
        self.assertEqual(osb.lower_values(hsb)[0].as_long(), -1)
        self.assertEqual(osb.upper_values(hsb)[0].as_long(), 1)
        osb.pop()
        self.assertEqual(osb.check(), helix.sat)
        self.assertEqual(osb.upper(hsb).as_long(), 10)

        # 6. Symba mixed-LIRA with boundary Real disequality terminates immediately (no Zeno loop)
        c_sz = helix.Context()
        osz = helix.Optimize(ctx=c_sz)
        osz.set(priority="box", optsmt_engine="symba", timeout=2000)
        xr, yr = helix.Reals("x y", ctx=c_sz)
        ir = helix.Int("i", ctx=c_sz)
        osz.add(xr >= -2, yr >= -2, xr <= 2, yr <= 6, xr != 2, ir >= 0, ir <= 3,
                xr <= helix.ToReal(ir) + helix.Q(1, 2, ctx=c_sz))
        hxr, hyr, hir = osz.maximize(xr), osz.maximize(yr), osz.maximize(ir)
        self.assertEqual(osz.check(), helix.sat)
        self.assertEqual([v.as_long() for v in osz.upper_values(hxr)], [0, 2, -1])
        self.assertEqual(osz.upper(hyr).as_long(), 6)
        self.assertEqual(osz.upper(hir).as_long(), 3)

        # 7. Open Real Pareto terminates immediately with unknown (no 10k-step hang)
        c_po = helix.Context()
        opo = helix.Optimize(ctx=c_po)
        opo.set(priority="pareto", timeout=2000)
        xp, yp = helix.Reals("x y", ctx=c_po)
        opo.add(xp >= 0, yp >= 0, xp + yp < 10)
        opo.maximize(xp)
        opo.maximize(yp)
        self.assertEqual(opo.check(), helix.unknown)

        # 8. Multi-unbounded lex (2 unbounded objs -> bounded 3rd / MaxSMT 3rd)
        c_u2 = helix.Context()
        ou2 = helix.Optimize(ctx=c_u2)
        ux, uy, uz = helix.Ints("x y z", ctx=c_u2)
        up = helix.Bool("p", ctx=c_u2)
        ou2.add(ux >= 0, uy >= 0, uz >= 0, uz <= 10,
                helix.Or(uy == 0, uz <= 3),
                helix.Implies(uy > 0, helix.Not(up)))
        hux, huy, huz = ou2.maximize(ux), ou2.maximize(uy), ou2.maximize(uz)
        hup = ou2.add_soft(up, 5)
        self.assertEqual(ou2.check(), helix.sat)
        self.assertEqual(ou2.upper_values(hux)[0].as_long(), 1)
        self.assertEqual(ou2.upper_values(huy)[0].as_long(), 1)
        self.assertEqual(ou2.upper(huz).as_long(), 3)
        self.assertEqual(ou2.lower(hup).as_long(), 5)

        # 9. Invalid / non-finite soft weights rejected via API
        c_bw = helix.Context()
        obw = helix.Optimize(ctx=c_bw)
        bp = helix.Bool("bp", ctx=c_bw)
        for bad_w in ("1/0", "0/0", "-3"):
            with self.assertRaises(helix.HelixException):
                obw.add_soft(bp, weight=bad_w)

        # 10. sexpr() -> from_string() round-trip with fractional soft weight, quoted :id, empty soft group
        c_rt1 = helix.Context()
        ort1 = helix.Optimize(ctx=c_rt1)
        rp = helix.Bool("rp", ctx=c_rt1)
        ort1.add(helix.Not(rp))
        ort1.add_soft(rp, weight=Fraction(3, 2), id="g 1")
        ort1.add_soft(rp, weight=0, id="g0")
        sx = ort1.sexpr()
        c_rt2 = helix.Context()
        ort2 = helix.Optimize(ctx=c_rt2)
        ort2.from_string(sx)
        self.assertEqual(len(ort2.objectives()), 2)
        self.assertEqual(ort2.check(), helix.sat)

        # 11. from_string() preserves :named assertions for unsat_core()
        c_nm = helix.Context()
        onm = helix.Optimize(ctx=c_nm)
        onm.from_string(
            "(set-option :produce-unsat-cores true)\n"
            "(declare-const x Int)\n"
            "(assert (! (> x 5) :named p1))\n"
            "(assert (! (< x 2) :named p2))\n"
            "(minimize x)\n"
        )
        self.assertEqual(onm.check(), helix.unsat)
        self.assertEqual({str(t) for t in onm.unsat_core()}, {"p1", "p2"})

        # 12. OPB parsing with no-space `min:`, uppercase `MIN:`, and normalized non-negative PB indices
        for opb_txt, exp in (
            ("min:+3 x1 +2 x2;\n+1 x1 +1 x2 >= 1;\n", 2),
            ("MIN: +3 x1 +2 x2;\n+1 x1 +1 x2 >= 1;\n", 2),
            ("min: +3 x1 +2 x2;\n+2 x1 -3 x2 >= -1;\n+1 x1 +1 x2 >= 1;\n", 3),
        ):
            c_opb = helix.Context()
            oopb = helix.Optimize(ctx=c_opb)
            oopb.from_string(opb_txt)
            self.assertNotIn("pbge -", oopb.sexpr())
            self.assertEqual(oopb.check(), helix.sat)
            self.assertEqual(oopb.lower(helix.OptimizeObjective(oopb, 0, False)).as_long(), exp)

        # 13. Combined UF/Array/DT linear OMT + NRA attainable rational + LRA constant-expr coeffs
        combined_cases = [
            (
                "(declare-fun f (Real) Real)(declare-const x Real)"
                "(assert (>= x 0.0))(assert (<= x 3.0))(assert (= (f x) 1.0))(maximize x)",
                (0, Fraction(3), 0),
            ),
            (
                "(declare-fun f (Real) Real)(declare-const x Real)"
                "(assert (>= x 0.0))(assert (= (f x) 1.0))(maximize x)",
                (1, Fraction(0), 0),
            ),
            (
                "(declare-fun f (Real) Real)(declare-const x Real)"
                "(assert (>= x 0.0))(assert (<= x 3.0))(assert (= (f x) 1.0))(assert (= (f 3.0) 2.0))(maximize x)",
                (0, Fraction(3), -1),
            ),
            (
                "(declare-const a (Array Int Real))(declare-const x Real)"
                "(assert (>= x 0.0))(assert (<= x 10.0))(assert (<= (select (store a 0 x) 0) 3.5))(maximize x)",
                (0, Fraction(7, 2), 0),
            ),
            (
                "(declare-fun g (Bool) Int)(declare-const b Bool)(declare-const x Int)"
                "(assert (<= (g true) 1000000000000000000000000000000))(assert (<= (g false) 3))"
                "(assert (= x (g b)))(maximize x)",
                (0, Fraction(10**30), 0),
            ),
            (
                "(declare-const x Real)(assert (<= (* x x) 4.0))(maximize x)",
                (0, Fraction(2), 0),
            ),
            (
                "(set-logic QF_LRA)(declare-const x Real)"
                "(assert (>= x 0.0))(assert (<= (* (/ 1.0 2.0) x) 3.0))(maximize x)",
                (0, Fraction(6), 0),
            ),
        ]
        for smt_txt, expected in combined_cases:
            c_comb = helix.Context()
            o_comb = helix.Optimize(ctx=c_comb)
            o_comb.from_string(smt_txt)
            self.assertEqual(o_comb.check(), helix.sat, msg=smt_txt)
            h_comb = helix.OptimizeObjective(o_comb, 0, True)
            self.assertEqual(_val_tuple_from_helix(o_comb.upper_values(h_comb)), expected, msg=smt_txt)

        # 14. Datatype sexpr() -> from_string() round-trip
        c_dt1 = helix.Context()
        o_dt1 = helix.Optimize(ctx=c_dt1)
        o_dt1.from_string(
            "(declare-datatypes ((Pair 0)) (((mk (fst Int) (snd Int)))))\n"
            "(declare-const p Pair)\n"
            "(assert (>= (fst p) 4))\n"
            "(minimize (fst p))\n"
        )
        dt_sx = o_dt1.sexpr()
        self.assertIn("(declare-datatypes", dt_sx)
        c_dt2 = helix.Context()
        o_dt2 = helix.Optimize(ctx=c_dt2)
        o_dt2.from_string(dt_sx)
        self.assertEqual(o_dt2.check(), helix.sat)
        self.assertEqual(o_dt2.lower(helix.OptimizeObjective(o_dt2, 0, False)).as_long(), 4)

        # 15. opt.set(validate=True) across lex, box (incl. assumption switching & bit_level),
        #     pareto, MaxSAT, tracked assertions, and on_model dynamic cuts.
        c_val = helix.Context()
        o_val = helix.Optimize(ctx=c_val)
        o_val.set(priority="box", validate=True)
        vx = helix.Int("x", c_val)
        va, vt = helix.Bools("a t", c_val)
        o_val.add(vx >= 0, vx <= 10)
        o_val.assert_and_track(vx >= 9, vt)
        hs_v = o_val.add_soft(va, 1, id="sg")
        o_val.add_soft(vx <= 4, 1, id="sg")
        hx_v = o_val.minimize(vx)
        self.assertEqual(o_val.check(helix.Not(va)), helix.sat)
        self.assertEqual(o_val.lower(hs_v).as_long(), 2)
        self.assertEqual(o_val.lower(hx_v).as_long(), 9)
        self.assertEqual(o_val.check(), helix.sat)
        self.assertEqual(o_val.lower(hs_v).as_long(), 1)
        self.assertEqual(o_val.lower(hx_v).as_long(), 9)

        c_bv = helix.Context()
        o_bv = helix.Optimize(ctx=c_bv)
        o_bv.set(priority="box", bv_box_engine="bit_level", bv_box_threads=2, validate=True)
        ba, bb = helix.BitVecs("a b", 8, c_bv)
        o_bv.add(helix.ULE(ba, 25), helix.UGE(bb, 4), helix.ULE(bb, 20))
        hba, hbb = o_bv.maximize(ba), o_bv.minimize(bb)
        self.assertEqual(o_bv.check(), helix.sat)
        self.assertEqual(o_bv.upper(hba).as_long(), 25)
        self.assertEqual(o_bv.lower(hbb).as_long(), 4)
        self.assertEqual(o_bv.check(), helix.sat)
        self.assertEqual(o_bv.check(), helix.unsat)

        c_par = helix.Context()
        o_par = helix.Optimize(ctx=c_par)
        o_par.set(priority="pareto", validate=True)
        px, py = helix.Ints("x y", c_par)
        o_par.add(px >= 0, py >= 0, px + py <= 3)
        o_par.maximize(px)
        o_par.maximize(py)
        pts = []
        while o_par.check() == helix.sat:
            m = o_par.model()
            pts.append((m[px].as_long(), m[py].as_long()))
        self.assertEqual(sorted(pts), [(0, 3), (1, 2), (2, 1), (3, 0)])

        # 16. Long-tail regressions: min(bv) UNSAT bounds, Pareto exhaustion restart,
        #     priority round-trip without intermediate check(), and QF_AUFLIRA combined-theory optimum.
        c_bvu = helix.Context()
        o_bvu = helix.Optimize(ctx=c_bvu)
        o_bvu.set(validate=True)
        bv_u = helix.BitVec("b", 8, c_bvu)
        ix_u = helix.Int("x", c_bvu)
        o_bvu.add(ix_u >= 0, helix.ULE(bv_u, 15))
        o_bvu.minimize(bv_u)
        injected = [False]
        def cb_unsat(m):
            if not injected[0]:
                injected[0] = True
                o_bvu.add(ix_u < -10)
        o_bvu.set_on_model(cb_unsat)
        self.assertEqual(o_bvu.check(), helix.unsat)
        o_bvu.set_on_model(None)

        # Pareto post-exhaustion restart + pareto -> lex -> pareto round-trip without check()
        self.assertEqual(o_par.check(), helix.sat)
        o_par.set(priority="lex")
        o_par.set(priority="pareto")
        pts_after = []
        while o_par.check() == helix.sat:
            m = o_par.model()
            pts_after.append((m[px].as_long(), m[py].as_long()))
        self.assertEqual(sorted(pts_after), [(0, 3), (1, 2), (2, 1), (3, 0)])

        # QF_AUFLIRA seed 22478 (exact 10, not 11 - eps) + guarded UF (5/2 - eps)
        for smt_lt, exp_lt in [
            (
                "(declare-const ix Int)(declare-const rx Real)(declare-const a (Array Int Real))"
                "(assert (>= ix (- 2)))(assert (<= ix 6))(assert (>= rx 0.0))(assert (<= rx 5.0))"
                "(assert (>= 4.0 (select (store a 0 rx) 0)))(maximize (+ (to_real ix) rx))",
                (0, Fraction(10), 0),
            ),
            (
                "(declare-fun f (Real) Real)(declare-const x Real)"
                "(assert (>= x 0.0))(assert (<= x 3.0))"
                "(assert (= (f x) 1.0))(assert (= (f 2.5) 2.0))(assert (= (f 3.0) 2.0))"
                "(assert (=> (> x 2.5) (= (f x) 2.0)))(maximize x)",
                (0, Fraction(5, 2), -1),
            ),
        ]:
            c_lt = helix.Context()
            o_lt = helix.Optimize(ctx=c_lt)
            o_lt.set(validate=True)
            o_lt.from_string(smt_lt)
            self.assertEqual(o_lt.check(), helix.sat, msg=smt_lt)
            self.assertEqual(
                _val_tuple_from_helix(o_lt.upper_values(helix.OptimizeObjective(o_lt, 0, True))),
                exp_lt,
                msg=smt_lt,
            )

        # 17. Nuclear long-tail regressions: multi-unb BV+MaxSMT+Real exact `3 - eps`,
        #     core_minimize=True with core-guided MaxSMT & unused Array/UF declarations,
        #     and FP/Strings/quoted-id roundtrip with validate=True.
        c_mu = helix.Context()
        o_mu = helix.Optimize(ctx=c_mu)
        o_mu.set(priority="lex", optsmt_lex_after_unbounded=True, validate=True)
        ux, uy = helix.Ints("x y", c_mu)
        ur = helix.Real("r", c_mu)
        ub = helix.BitVec("b", 4, c_mu)
        up = helix.Bool("p", c_mu)
        o_mu.add(ux >= 0, uy >= 0, ur >= 0, ur <= 5, helix.ULE(ub, 10))
        o_mu.add(helix.Implies(ux >= 1, ur < 3), helix.Implies(uy >= 1, helix.ULE(ub, 6)))
        o_mu.add(helix.Implies(helix.And(ux >= 1, up), uy <= 0))
        o_mu.maximize(ux); o_mu.maximize(uy); hb_mu = o_mu.maximize(ub)
        hs_mu = o_mu.add_soft(up, 4); hr_mu = o_mu.maximize(ur)
        self.assertEqual(o_mu.check(), helix.sat)
        self.assertEqual(_val_tuple_from_helix(o_mu.upper_values(hb_mu)), (0, Fraction(6), 0))
        self.assertEqual(_val_tuple_from_helix(o_mu.lower_values(hs_mu)), (0, Fraction(4), 0))
        self.assertEqual(_val_tuple_from_helix(o_mu.upper_values(hr_mu)), (0, Fraction(3), -1))

        c_cm = helix.Context()
        o_cm = helix.Optimize(ctx=c_cm)
        o_cm.set(core_minimize=True, enable_sat=False, maxsat_engine="rc2bin", validate=True)
        _unused_uf = helix.Function("uf_unused", helix.IntSort(c_cm), helix.IntSort(c_cm))
        _unused_arr = helix.Array("arr_unused", helix.BitVecSort(16, c_cm), helix.BitVecSort(16, c_cm))
        cm_a, cm_b, cm_t = helix.Bools("a b t", c_cm)
        cm_bv = helix.BitVec("bv", 16, c_cm)
        o_cm.add(helix.ULE(cm_bv, 20))
        o_cm.assert_and_track(helix.Not(cm_a), cm_t)
        o_cm.add_soft(cm_a, 3); o_cm.add_soft(cm_b, 2)
        self.assertEqual(o_cm.check(cm_b), helix.sat)
        self.assertEqual(o_cm.check(cm_a), helix.unsat)
        self.assertEqual({str(x) for x in o_cm.unsat_core()}, {"a", "t"})

        # 18. Interrupt-and-recover (without push/pop), mid-push translate()+pop(), and edge weights/objectives.
        c_ir = helix.Context()
        o_ir = helix.Optimize(ctx=c_ir)
        o_ir.set(priority="box", optsmt_engine="symba", maxsat_engine="rc2bin", validate=True)
        ir_x, ir_y = helix.Ints("x y", c_ir)
        ir_b = helix.BitVec("b", 16, c_ir)
        ir_p = helix.Bool("p", c_ir)
        o_ir.add(ir_x >= 0, ir_x <= 15, ir_y >= 0, ir_y <= 15, ir_x + ir_y <= 20, helix.ULE(ir_b, 50000))
        o_ir.add(helix.Implies(ir_p, ir_x <= 5))
        hs_ir = o_ir.add_soft(ir_p, 4, id="g")
        hx_ir = o_ir.maximize(ir_x)
        hb_ir = o_ir.maximize(ir_b)
        for rl in (1, 5, 20):
            o_ir.add(helix.BoolVal(True, c_ir))
            o_ir.set(rlimit=rl, timeout=0)
            ri = o_ir.check()
            self.assertIn(ri, (helix.sat, helix.unknown))
            o_ir.set(rlimit=0, timeout=4000)
            if ri == helix.sat:
                o_ir.add(helix.BoolVal(True, c_ir))
            self.assertEqual(o_ir.check(), helix.sat)
            self.assertEqual(o_ir.upper(hs_ir).as_long(), 0)
            self.assertEqual(o_ir.upper(hx_ir).as_long(), 15)
            self.assertEqual(o_ir.upper(hb_ir).as_long(), 50000)

        # translate() while inside push() -> pop() -> re-solve + weight-0 & huge rational weights
        c_tr = helix.Context()
        o_tr = helix.Optimize(ctx=c_tr)
        o_tr.set(priority="box", bv_box_engine="bit_level", bv_box_threads=4, validate=True)
        tb0, tb1 = helix.BitVecs("b0 b1", 16, c_tr)
        o_tr.add(helix.ULE(tb0, 200), helix.ULE(tb1, 150))
        o_tr.push()
        o_tr.add(helix.ULE(tb0, 80))
        o_tr.maximize(tb0); o_tr.minimize(tb1)
        self.assertEqual(o_tr.check(), helix.sat)
        c_tr2 = helix.Context()
        o_tr2 = o_tr.translate(c_tr2)
        o_tr2.set(validate=True)
        o_tr2.pop()
        tx2 = helix.Int("x2", c_tr2)
        o_tr2.add(tx2 >= 0, tx2 <= 9)
        htx2 = o_tr2.maximize(tx2)
        self.assertEqual(o_tr2.check(), helix.sat)
        self.assertEqual(o_tr2.upper(htx2).as_long(), 9)

        c_ew = helix.Context()
        o_ew = helix.Optimize(ctx=c_ew)
        o_ew.set(validate=True)
        o_ew.from_string(
            "(declare-const p Bool)(declare-const q Bool)(assert (not (and p q)))"
            "(assert-soft p :weight 0 :id g0)"
            "(assert-soft p :weight (/ 1 3) :id g1)"
            "(assert-soft q :weight (/ 1 7) :id g1)"
        )
        self.assertEqual(o_ew.check(), helix.sat)
        self.assertEqual(_val_tuple_from_helix(o_ew.upper_values(helix.OptimizeObjective(o_ew, 0, True))), (0, Fraction(0), 0))
        self.assertEqual(_val_tuple_from_helix(o_ew.upper_values(helix.OptimizeObjective(o_ew, 1, True))), (0, Fraction(1, 7), 0))

        # 19. incremental=True + enable_sat=True + on_model injecting multiple non-propositional Int cuts
        for eng in ("maxres", "rc2", "linear", "maxresw", "pd-maxres", "maxres-bin", "rc2bin"):
            c_om = helix.Context()
            o_om = helix.Optimize(ctx=c_om)
            o_om.set(priority="lex", enable_sat=True, incremental=True, maxsat_engine=eng, validate=True)
            oa, ob, oc = helix.Bools("a b c", c_om)
            ox = helix.Int("x", c_om)
            o_om.add(helix.Or(oa, ob), helix.Or(ob, oc))
            h_om = o_om.add_soft(oa, 4, id="g")
            o_om.add_soft(ob, 3, id="g")
            o_om.add_soft(oc, 2, id="g")
            inj = [False]
            def cb_om(m, o_om=o_om, oa=oa, ox=ox, inj=inj):
                if not inj[0]:
                    inj[0] = True
                    o_om.add(helix.Implies(oa, ox >= 5), ox <= 2)
            o_om.set_on_model(cb_om)
            self.assertEqual(o_om.check(), helix.sat, msg=eng)
            self.assertFalse(helix.is_true(o_om.model().eval(oa, True)), msg=eng)
            self.assertEqual(o_om.lower(h_om).as_long(), 4, msg=eng)
            o_om.set_on_model(None)

        # 20. from_string with quoted :named assertions + :produce-unsat-cores -> sexpr() roundtrip
        c_nm = helix.Context()
        o_nm = helix.Optimize(ctx=c_nm)
        o_nm.set(validate=True)
        o_nm.from_string(
            "(set-option :produce-unsat-cores true)\n"
            "(declare-const |var 1| Int)\n"
            "(assert (! (>= |var 1| 0) :named |c:ge0|))\n"
            "(assert (! (<= |var 1| 6) :named |c:le6|))\n"
            "(maximize |var 1|)\n"
        )
        self.assertEqual(o_nm.check(), helix.sat)
        self.assertEqual(o_nm.upper(helix.OptimizeObjective(o_nm, 0, True)).as_long(), 6)
        sx_nm = o_nm.sexpr()
        c_nm2 = helix.Context()
        o_nm2 = helix.Optimize(ctx=c_nm2)
        o_nm2.set(validate=True)
        o_nm2.from_string(sx_nm)
        self.assertEqual(o_nm2.check(), helix.sat)
        self.assertEqual(o_nm2.upper(helix.OptimizeObjective(o_nm2, 0, True)).as_long(), 6)

        # 21. String / Regex / DT-with-String / Array-of-String pretty-printing & translate() model str()
        import gc
        c_str = helix.Context()
        o_str = helix.Optimize(ctx=c_str)
        o_str.set(validate=True)
        o_str.from_string(
            "(declare-datatypes ((SPair 0)) (((mksp (fst Int) (snd String)))))\n"
            "(declare-const sp SPair)\n"
            "(declare-const s String)\n"
            "(assert (>= (fst sp) 0)) (assert (<= (fst sp) 4))\n"
            "(assert (str.contains s \"a\")) (assert (<= (str.len s) 3))\n"
            "(assert (str.in_re (snd sp) (re.+ (str.to_re \"b\"))))\n"
            "(maximize (fst sp))\n"
        )
        for a in o_str.assertions():
            self.assertTrue(len(str(a)) > 0)
        self.assertEqual(o_str.check(), helix.sat)
        m_str = o_str.model()
        self.assertIn("s =", str(m_str))
        for d in m_str.decls():
            if d.name() == "s":
                self.assertFalse(helix.is_app(m_str[d]))
                self.assertTrue(str(m_str[d]).startswith("\""))
        c_str2 = helix.Context()
        o_str2 = o_str.translate(c_str2)
        del m_str, o_str, c_str
        gc.collect()
        self.assertIn("s =", str(o_str2.model()))
        self.assertEqual(o_str2.check(), helix.sat)
        self.assertEqual(o_str2.upper(helix.OptimizeObjective(o_str2, 0, True)).as_long(), 4)

        # 22. Z3 aliases (bv2int b) [unsigned] and ((_ int2bv w) x) with opt.validate=True
        for pri in ("lex", "box"):
            c_bi = helix.Context()
            o_bi = helix.Optimize(ctx=c_bi)
            o_bi.set(priority=pri, validate=True)
            o_bi.from_string(
                "(declare-const b (_ BitVec 4))\n"
                "(declare-const x Int) (declare-const s Int)\n"
                "(assert (bvule b (_ bv14 4)))\n"
                "(assert (= x (bv2int b)))\n"
                "(assert (= s (sbv_to_int b)))\n"
                "(assert (= ((_ int2bv 4) x) b))\n"
                "(maximize x)\n"
                "(maximize s)\n"
            )
            self.assertEqual(o_bi.check(), helix.sat, msg=pri)
            self.assertEqual(o_bi.upper(helix.OptimizeObjective(o_bi, 0, True)).as_long(), 14, msg=pri)
            self.assertEqual(
                o_bi.upper(helix.OptimizeObjective(o_bi, 1, True)).as_long(),
                -2 if pri == "lex" else 7,
                msg=pri,
            )

        # 23. Optimize.set() accepts module-prefixed ('opt.*') and hyphenated parameter names (Z3 parity)
        c_pr = helix.Context()
        o_pr = helix.Optimize(ctx=c_pr)
        o_pr.set("opt.priority", "box", "opt.maxsat-engine", "rc2", "opt.validate", True)
        px, py = helix.Ints("px py", c_pr)
        o_pr.add(px >= 0, py >= 0, px + py <= 6)
        hpx = o_pr.maximize(px); hpy = o_pr.maximize(py)
        self.assertEqual(o_pr.check(), helix.sat)
        self.assertEqual(o_pr.upper(hpx).as_long(), 6)
        self.assertEqual(o_pr.upper(hpy).as_long(), 6)
        with self.assertRaises(helix.HelixException):
            o_pr.set("opt.no_such_param", True)


if __name__ == "__main__":
    unittest.main()
