"""Comprehensive tests and Z3 differential checks for Helix's Optimize / OMT API."""

import copy
from fractions import Fraction
import io
import os
import random
import tempfile
import unittest
from contextlib import redirect_stdout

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
    eps_c = vec[2].as_long()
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


if __name__ == "__main__":
    unittest.main()
